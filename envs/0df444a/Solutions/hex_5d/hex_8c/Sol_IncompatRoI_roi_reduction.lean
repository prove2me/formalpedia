-- Prove2me | solution 1 for IncompatRoI.roi_reduction
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:25:47.736107+00:00
-- url     : https://prove2.me/submissions/e42d5b7d-2218-4cab-8566-f97c780d3771

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness

open scoped Matrix ComplexOrder

open IncompatRoI

set_option linter.unusedSectionVars false

/-- The map with Choi operator `C`: `ρ ↦ Σ_{r,r'} ρ_{rr'} C_{(·,r),(·,r')}`. -/
private noncomputable def choiInvP5 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (C : Matrix (B × A) (B × A) ℂ) : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun ρ := Matrix.of fun b b' => ∑ r, ∑ r', ρ r r' * C (b, r) (b', r')
  map_add' ρ σ := by
    ext b b'
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c ρ := by
    ext b b'
    simp [Finset.mul_sum, mul_assoc]

section P5

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

private lemma choiInvP5_apply (C : Matrix (B × A) (B × A) ℂ) (ρ : Matrix A A ℂ) (b b' : B) :
    choiInvP5 C ρ b b' = ∑ r, ∑ r', ρ r r' * C (b, r) (b', r') := rfl

private lemma choi_choiInvP5 (C : Matrix (B × A) (B × A) ℂ) : choi (choiInvP5 C) = C := by
  ext p q
  simp only [choi, Matrix.of_apply, choiInvP5_apply, Matrix.single_apply]
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

private lemma choiInvP5_choi (Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : choiInvP5 (choi Ψ) = Ψ := by
  apply LinearMap.ext
  intro ρ
  ext b b'
  rw [choiInvP5_apply]
  conv_rhs => rw [Matrix.matrix_eq_sum_single ρ]
  simp only [map_sum, Matrix.sum_apply, choi, Matrix.of_apply]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun r' _ => ?_))
  rw [show Matrix.single r r' (ρ r r') = ρ r r' • Matrix.single r r' (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, Matrix.smul_apply, smul_eq_mul]

private lemma choi_sum {X : Type} [Fintype X] (I : X → (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)) :
    choi (∑ x, I x) = ∑ x, choi (I x) := by
  ext p q
  simp [choi, LinearMap.sum_apply, Matrix.sum_apply]

private lemma choiInvP5_sum {X : Type} [Fintype X] (C : X → Matrix (B × A) (B × A) ℂ) :
    ∑ x, choiInvP5 (C x) = choiInvP5 (∑ x, C x) := by
  apply LinearMap.ext
  intro ρ
  ext b b'
  simp only [LinearMap.sum_apply, Matrix.sum_apply, choiInvP5_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_comm]

private lemma trace_choiInvP5 (C : Matrix (B × A) (B × A) ℂ) (ρ : Matrix A A ℂ) :
    (choiInvP5 C ρ).trace = ∑ r, ∑ r', ρ r r' * ptraceLeft C r r' := by
  simp only [Matrix.trace, Matrix.diag, choiInvP5_apply, ptraceLeft, Matrix.of_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_comm]

private lemma choi_psd_of_CP (Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΨ : IsCP Ψ) :
    (choi Ψ).PosSemidef := by
  let e := Fintype.equivFin A
  let w : (A × Fin (Fintype.card A)) → ℂ := fun p => if p.1 = e.symm p.2 then 1 else 0
  have hΩ : (Matrix.vecMulVec w (star w)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star w
  have h := hΨ (Fintype.card A) _ hΩ
  have heq : choi Ψ = (ampliate (Fin (Fintype.card A)) Ψ (Matrix.vecMulVec w (star w))).submatrix
      (Prod.map id e) (Prod.map id e) := by
    ext p q
    simp only [Matrix.submatrix_apply, Prod.map, ampliate, choi, Matrix.of_apply, id]
    have hm : Matrix.single p.2 q.2 (1 : ℂ) = Matrix.of fun a a' =>
        Matrix.vecMulVec w (star w) (a, e p.2) (a', e q.2) := by
      ext a a'
      simp only [Matrix.of_apply, Matrix.vecMulVec_apply, w, Matrix.single_apply, Pi.star_apply,
        Equiv.symm_apply_apply]
      by_cases h1 : a = p.2 <;> by_cases h2 : a' = q.2 <;> simp [h1, h2, eq_comm]
    rw [hm]
  rw [heq]
  exact h.submatrix _

/-- Entries of the congruence `K_iᴴ C K_i` used for complete positivity. -/
private lemma congr_entry (C : Matrix (B × A) (B × A) ℂ) {k : ℕ} (u : A × Fin k → ℂ)
    (p q : B × Fin k) :
    ((Matrix.of fun (s : B × A) (t : B × Fin k) => if s.1 = t.1 then star (u (s.2, t.2)) else 0)ᴴ *
        C * (Matrix.of fun (s : B × A) (t : B × Fin k) => if s.1 = t.1 then star (u (s.2, t.2)) else 0))
        p q =
      ∑ r, ∑ r', u (r, p.2) * C (p.1, r) (q.1, r') * star (u (r', q.2)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type]
  simp only [apply_ite star, star_star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero]
  have hin : ∀ (y : B) (z : A), (∑ x2 : B, ∑ x3 : A, if x2 = p.1 then u (x3, p.2) * C (x2, x3) (y, z)
      else 0) = ∑ x3 : A, u (x3, p.2) * C (p.1, x3) (y, z) := by
    intro y z
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, hin, Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma CP_of_psd (C : Matrix (B × A) (B × A) ℂ) (hC : C.PosSemidef) :
    IsCP (choiInvP5 C) := by
  intro k X hX
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX
  let K : Fin m → Matrix (B × A) (B × Fin k) ℂ := fun i =>
    Matrix.of fun (s : B × A) (t : B × Fin k) => if s.1 = t.1 then star (v i (s.2, t.2)) else 0
  have heq : ampliate (Fin k) (choiInvP5 C) X = ∑ i, (K i)ᴴ * C * K i := by
    ext p q
    rw [Matrix.sum_apply]
    simp only [K, congr_entry]
    simp only [ampliate, Matrix.of_apply, choiInvP5_apply, hv, Matrix.sum_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun r' _ => Finset.sum_congr rfl (fun i _ => by ring))
  rw [heq]
  exact Matrix.posSemidef_sum _ (fun i _ => hC.conjTranspose_mul_mul_same (K i))

end P5
section Pair

variable {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- The joint outcome `(p, q)` as an element of the dependent product `Π j, ![P, Q] j`. -/
private def pj (p : P) (q : Q) : (j : Fin 2) → ![P, Q] j := (piFinTwoEquiv ![P, Q]).symm (p, q)

private lemma pj_zero (p : P) (q : Q) : pj p q 0 = p := rfl
private lemma pj_one (p : P) (q : Q) : pj p q 1 = q := rfl

private lemma pj_eta (f : (j : Fin 2) → ![P, Q] j) : pj (f 0) (f 1) = f :=
  (piFinTwoEquiv ![P, Q]).symm_apply_apply f

private lemma sum_pair {M : Type} [AddCommMonoid M] (g : ((j : Fin 2) → ![P, Q] j) → M) :
    ∑ f, g f = ∑ p : P, ∑ q : Q, g (pj p q) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (piFinTwoEquiv ![P, Q]) g (fun pq => g (pj pq.1 pq.2))
    (fun f => by simp only [pj]; rw [Prod.mk.eta, Equiv.symm_apply_apply])).trans rfl

private lemma update_pj_zero (p p' : P) (q : Q) :
    Function.update (pj p q) 0 p' = pj p' q := by
  funext j
  fin_cases j <;> rfl

private lemma update_pj_one (p : P) (q q' : Q) :
    Function.update (pj p q) 1 q' = pj p q' := by
  funext j
  fin_cases j <;> rfl

private lemma ptraceExcept_apply' {n : ℕ} {B : Fin n → Type} [∀ i, Fintype (B i)]
    [∀ i, DecidableEq (B i)] (i : Fin n)
    (Y : Matrix ((j : Fin n) → B j) ((j : Fin n) → B j) ℂ) (b b' : B i) :
    ptraceExcept i Y b b' = ∑ x : ((j : Fin n) → B j), if x i = b then Y x (Function.update x i b') else 0 :=
  rfl

private lemma ptrace0 (Y : Matrix ((j : Fin 2) → ![P, Q] j) ((j : Fin 2) → ![P, Q] j) ℂ) (p p' : P) :
    ptraceExcept (B := ![P, Q]) 0 Y p p' = ∑ q : Q, Y (pj p q) (pj p' q) := by
  change (∑ x : ((j : Fin 2) → ![P, Q] j),
    @ite ℂ (x 0 = p) (pairDecEq 0 (x 0) p) (Y x (Function.update x 0 p')) 0) = _
  rw [sum_pair]
  simp only [pj_zero, update_pj_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single p]
  · exact if_pos rfl
  · intro b _ hb; exact if_neg hb
  · intro h; exact absurd (Finset.mem_univ p) h

private lemma ptrace1 (Y : Matrix ((j : Fin 2) → ![P, Q] j) ((j : Fin 2) → ![P, Q] j) ℂ) (q q' : Q) :
    ptraceExcept (B := ![P, Q]) 1 Y q q' = ∑ p : P, Y (pj p q) (pj p q') := by
  change (∑ x : ((j : Fin 2) → ![P, Q] j),
    @ite ℂ (x 1 = q) (pairDecEq 1 (x 1) q) (Y x (Function.update x 1 q')) 0) = _
  rw [sum_pair]
  simp only [pj_one, update_pj_one]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single q]
  · exact if_pos rfl
  · intro b _ hb; exact if_neg hb
  · intro h; exact absurd (Finset.mem_univ q) h

end Pair

/-! ## General facts on Choi operators -/

section Gen

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

private lemma choi_inj {Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (h : choi Φ = choi Ψ) : Φ = Ψ := by
  rw [← choiInvP5_choi Φ, ← choiInvP5_choi Ψ, h]

private lemma isCP_iff (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : IsCP Φ ↔ (choi Φ).PosSemidef := by
  refine ⟨choi_psd_of_CP Φ, fun h => ?_⟩
  rw [← choiInvP5_choi Φ]
  exact CP_of_psd _ h

private lemma isTP_of_ptrace (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (h : ptraceLeft (choi Φ) = 1) :
    IsTP Φ := by
  intro ρ
  rw [← choiInvP5_choi Φ, trace_choiInvP5, h]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Matrix.trace, Matrix.diag]

private lemma ptrace_of_isTP (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (h : IsTP Φ) :
    ptraceLeft (choi Φ) = 1 := by
  ext r r'
  have h2 : ptraceLeft (choi Φ) r r' = (Φ (Matrix.single r r' 1)).trace := rfl
  rw [h2, h]
  by_cases hrr : r = r'
  · subst hrr; simp [Matrix.trace, Matrix.single_apply]
  · simp [Matrix.trace, Matrix.single_apply, Matrix.one_apply, hrr]

private lemma choi_smul_add (c r : ℂ) (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    choi (c • (Φ + r • Ψ)) = c • (choi Φ + r • choi Ψ) := by
  ext p q
  simp [choi]
  ring

private lemma measChannel_apply' {X : Type} [Fintype X] [DecidableEq X]
    (E : X → Matrix A A ℂ) (N : Matrix A A ℂ) (y y' : X) :
    measChannel E N y y' = if y = y' then (E y * N).trace else 0 := by
  unfold measChannel
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smulRight_apply, LinearMap.comp_apply,
    Matrix.traceLinearMap_apply, LinearMap.mulLeft_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : y = y'
  · subst h; simp
  · simp only [h, if_false]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact h rfl

private lemma choi_measChannel {X : Type} [Fintype X] [DecidableEq X] (E : X → Matrix A A ℂ)
    (x x' : X) (a a' : A) :
    choi (measChannel E) (x, a) (x', a') = if x = x' then E x a' a else 0 := by
  simp only [choi, Matrix.of_apply, measChannel_apply']
  split_ifs with h
  · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one,
      mul_zero]
    simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · rfl

private lemma measChannel_smul_add {X : Type} [Fintype X] [DecidableEq X] (c r : ℂ)
    (E M : X → Matrix A A ℂ) :
    c • (measChannel E + r • measChannel M) = measChannel (fun x => c • (E x + r • M x)) := by
  apply choi_inj
  rw [choi_smul_add]
  ext ⟨x, a⟩ ⟨x', a'⟩
  simp only [Matrix.smul_apply, Matrix.add_apply, choi_measChannel, smul_eq_mul]
  split_ifs <;> simp

private lemma isChannel_measChannel {X : Type} [Fintype X] [DecidableEq X]
    (M : X → Matrix A A ℂ) (hM : IsPOVM M) : IsChannel (measChannel M) := by
  constructor
  · rw [isCP_iff]
    -- block diagonal of the transposes
    have hsum : choi (measChannel M) = ∑ x, (Matrix.of fun (s : A) (t : X × A) =>
        if t.1 = x ∧ t.2 = s then (1 : ℂ) else 0)ᴴ * (M x)ᵀ *
        (Matrix.of fun (s : A) (t : X × A) => if t.1 = x ∧ t.2 = s then (1 : ℂ) else 0) := by
      ext ⟨x, a⟩ ⟨x', a'⟩
      rw [choi_measChannel, Matrix.sum_apply]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.transpose_apply]
      simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
        mul_zero]
      by_cases hxx : x = x'
      · subst hxx
        rw [if_pos rfl, Finset.sum_eq_single x]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      · rw [if_neg hxx]
        refine (Finset.sum_eq_zero fun y _ => ?_).symm
        by_cases hy : x = y
        · subst hy
          have hxx' : ¬ x' = x := fun h => hxx h.symm
          simp [hxx']
        · simp [hy]
    rw [hsum]
    exact Matrix.posSemidef_sum _ (fun x _ => ((hM.1 x).transpose).conjTranspose_mul_mul_same _)
  · apply isTP_of_ptrace
    ext a a'
    simp only [ptraceLeft, Matrix.of_apply, choi_measChannel]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have := congrArg (fun m => m a' a) hM.2
    simp only [Matrix.sum_apply, Matrix.one_apply] at this
    rw [this]
    by_cases h : a = a'
    · subst h; simp
    · simp [h, Ne.symm h]

end Gen

section Marg

variable {A : Type} [Fintype A] [DecidableEq A]
variable {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

private lemma choi_marginal0 (Θ : Matrix A A ℂ →ₗ[ℂ]
    Matrix ((j : Fin 2) → ![P, Q] j) ((j : Fin 2) → ![P, Q] j) ℂ) (p p' : P) (a a' : A) :
    choi (marginal (B := ![P, Q]) 0 Θ) (p, a) (p', a') =
      ∑ q : Q, choi Θ (pj p q, a) (pj p' q, a') := by
  simp only [choi, Matrix.of_apply, marginal, LinearMap.comp_apply]
  exact ptrace0 _ p p'

private lemma choi_marginal1 (Θ : Matrix A A ℂ →ₗ[ℂ]
    Matrix ((j : Fin 2) → ![P, Q] j) ((j : Fin 2) → ![P, Q] j) ℂ) (q q' : Q) (a a' : A) :
    choi (marginal (B := ![P, Q]) 1 Θ) (q, a) (q', a') =
      ∑ p : P, choi Θ (pj p q, a) (pj p q', a') := by
  simp only [choi, Matrix.of_apply, marginal, LinearMap.comp_apply]
  exact ptrace1 _ q q'

end Marg

/-! ## Joint maps built from Choi operators on `(P × Q) × A` -/

section Joint

variable {A : Type} [Fintype A] [DecidableEq A]
variable {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- Reindexing `Π j, ![P, Q] j` to `P × Q`. -/
private def phi (fa : ((j : Fin 2) → ![P, Q] j) × A) : (P × Q) × A := ((fa.1 0, fa.1 1), fa.2)

/-- The joint map whose Choi operator is `C'` (reindexed). -/
private noncomputable def jointOf (C' : Matrix ((P × Q) × A) ((P × Q) × A) ℂ) :
    Matrix A A ℂ →ₗ[ℂ] Matrix ((j : Fin 2) → ![P, Q] j) ((j : Fin 2) → ![P, Q] j) ℂ :=
  choiInvP5 (C'.submatrix phi phi)

private lemma choi_jointOf (C' : Matrix ((P × Q) × A) ((P × Q) × A) ℂ) :
    choi (jointOf C') = C'.submatrix phi phi := choi_choiInvP5 _

private lemma isCP_jointOf (C' : Matrix ((P × Q) × A) ((P × Q) × A) ℂ) (hC : C'.PosSemidef) :
    IsCP (jointOf C') := CP_of_psd _ (hC.submatrix phi)

private lemma isTP_jointOf (C' : Matrix ((P × Q) × A) ((P × Q) × A) ℂ)
    (hC : ∀ a a' : A, ∑ p : P, ∑ q : Q, C' ((p, q), a) ((p, q), a') = (1 : Matrix A A ℂ) a a') :
    IsTP (jointOf C') := by
  apply isTP_of_ptrace
  ext a a'
  rw [choi_jointOf]
  simp only [ptraceLeft, Matrix.of_apply, Matrix.submatrix_apply]
  rw [sum_pair]
  exact hC a a'

private lemma choi_marginal0_jointOf (C' : Matrix ((P × Q) × A) ((P × Q) × A) ℂ) (p p' : P)
    (a a' : A) :
    choi (marginal (B := ![P, Q]) 0 (jointOf C')) (p, a) (p', a') =
      ∑ q : Q, C' ((p, q), a) ((p', q), a') := by
  rw [choi_marginal0, choi_jointOf]
  rfl

private lemma choi_marginal1_jointOf (C' : Matrix ((P × Q) × A) ((P × Q) × A) ℂ) (q q' : Q)
    (a a' : A) :
    choi (marginal (B := ![P, Q]) 1 (jointOf C')) (q, a) (q', a') =
      ∑ p : P, C' ((p, q), a) ((p, q'), a') := by
  rw [choi_marginal1, choi_jointOf]
  rfl

/-- Block-diagonal assembly of positive semidefinite blocks. -/
private lemma blockdiag_psd (C : Q → Matrix (P × A) (P × A) ℂ) (hC : ∀ q, (C q).PosSemidef) :
    (Matrix.of fun (t t' : (P × Q) × A) =>
      if t.1.2 = t'.1.2 then C t.1.2 (t.1.1, t.2) (t'.1.1, t'.2) else 0).PosSemidef := by
  have hsum : (Matrix.of fun (t t' : (P × Q) × A) =>
      if t.1.2 = t'.1.2 then C t.1.2 (t.1.1, t.2) (t'.1.1, t'.2) else 0) =
      ∑ q, (Matrix.of fun (s : P × A) (t : (P × Q) × A) =>
        if t.1.2 = q ∧ t.1.1 = s.1 ∧ t.2 = s.2 then (1 : ℂ) else 0)ᴴ * C q *
        (Matrix.of fun (s : P × A) (t : (P × Q) × A) =>
          if t.1.2 = q ∧ t.1.1 = s.1 ∧ t.2 = s.2 then (1 : ℂ) else 0) := by
    ext ⟨⟨p, q⟩, a⟩ ⟨⟨p', q'⟩, a'⟩
    rw [Matrix.sum_apply]
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
      mul_zero]
    simp only [Fintype.sum_prod_type]
    by_cases hqq : q = q'
    · subst hqq
      rw [if_pos rfl, Finset.sum_eq_single q]
      · simp [ite_and, Finset.sum_ite_eq]
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · rw [if_neg hqq]
      refine (Finset.sum_eq_zero fun y _ => ?_).symm
      by_cases hy : q = y
      · subst hy
        have hqq' : ¬ q' = q := fun h => hqq h.symm
        simp [hqq']
      · simp [hy]
  rw [hsum]
  exact Matrix.posSemidef_sum _ (fun q _ => (hC q).conjTranspose_mul_mul_same _)

end Joint

private lemma trace_mul_single' {A : Type} [Fintype A] [DecidableEq A] (K : Matrix A A ℂ) (a a' : A) :
    (K * Matrix.single a a' (1 : ℂ)).trace = K a' a := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one,
    mul_zero]
  simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private lemma trace_mul_eq {A : Type} [Fintype A] [DecidableEq A] (K ρ : Matrix A A ℂ) :
    (K * ρ).trace = ∑ a, ∑ a', ρ a a' * K a' a := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring

private lemma one_add_ne (r : ℝ) (hr : 0 ≤ r) : (1 + (r : ℂ)) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

private lemma isTP_comb {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (r : ℝ) (hr : 0 ≤ r) (Λ N : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΛ : IsTP Λ) (hN : IsTP N) :
    IsTP ((1 + (r : ℂ))⁻¹ • (Λ + (r : ℂ) • N)) := by
  intro ρ
  simp only [LinearMap.smul_apply, LinearMap.add_apply, Matrix.trace_smul, Matrix.trace_add,
    hΛ ρ, hN ρ, smul_eq_mul]
  have := one_add_ne r hr
  field_simp

/-- The Choi operator of `ρ ↦ Σ_x I^x(ρ) ⊗ |x⟩⟨x|`, indexed by `(B × X) × A`. -/
private noncomputable def jointC {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [DecidableEq X] (I : X → (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)) :
    Matrix ((B × X) × A) ((B × X) × A) ℂ :=
  Matrix.of fun t t' => if t.1.2 = t'.1.2 then choi (I t.1.2) (t.1.1, t.2) (t'.1.1, t'.2) else 0

private lemma jointC_apply {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [DecidableEq X] (I : X → (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ))
    (b b' : B) (x x' : X) (a a' : A) :
    jointC I ((b, x), a) ((b', x'), a') = if x = x' then choi (I x) (b, a) (b', a') else 0 := rfl

/-- Part 1: the channel-POVM RoI equals the RoI of `(Λ, Γ^E)`. -/
private lemma part1 {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype X] [DecidableEq X] (Λ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΛ : IsChannel Λ)
    (E : X → Matrix A A ℂ) (hE : IsPOVM E) :
    RoIChannelPOVM Λ E = RoI (pairFam Λ (measChannel E)) := by
  unfold RoIChannelPOVM RoI
  congr 1
  ext r
  constructor
  · rintro ⟨hr, N, M, hN, hM, I, hCP, hTP, hsum, htr⟩
    set c : ℂ := (1 + (r : ℂ))⁻¹ with hc
    have hc1 : c * (1 + (r : ℂ)) = 1 := inv_mul_cancel₀ (one_add_ne r hr)
    have hptr : ∀ x a a', ∑ b, choi (I x) (b, a) (b, a') = (c • (E x + (r : ℂ) • M x)) a' a := by
      intro x a a'
      have : ∑ b, choi (I x) (b, a) (b, a') = (I x (Matrix.single a a' 1)).trace := rfl
      rw [this, htr, trace_mul_single']
    refine ⟨hr, pairFam N (measChannel M), Fin.forall_fin_two.mpr ⟨hN, isChannel_measChannel M hM⟩,
      ?_⟩
    · refine ⟨jointOf (jointC I), ⟨isCP_jointOf (jointC I) (blockdiag_psd (fun x => choi (I x))
        (fun x => choi_psd_of_CP _ (hCP x))), isTP_jointOf (jointC I) ?_⟩, ?_⟩
      · intro a a'
        have h1 : ∀ (b : B) (x : X), jointC I ((b, x), a) ((b, x), a') = choi (I x) (b, a) (b, a') :=
          fun b x => by rw [jointC_apply, if_pos rfl]
        rw [Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => h1 b x, Finset.sum_comm,
          Finset.sum_congr rfl fun x _ => hptr x a a', ← Matrix.sum_apply]
        have hS : ∑ x, c • (E x + (r : ℂ) • M x) = 1 := by
          rw [← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.smul_sum, hE.2, hM.2]
          rw [show (1 : Matrix A A ℂ) + (r : ℂ) • 1 = (1 + (r : ℂ)) • 1 by rw [add_smul, one_smul],
            smul_smul, hc1, one_smul]
        rw [hS, Matrix.one_apply, Matrix.one_apply]
        by_cases haa : a' = a
        · subst haa; rfl
        · rw [if_neg haa, if_neg (Ne.symm haa)]
      · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
        · show marginal (B := ![B, X]) 0 (jointOf (jointC I)) = c • (Λ + (r : ℂ) • N)
          apply choi_inj
          have key : ∀ (b b' : B) (a a' : A),
              choi (marginal (B := ![B, X]) 0 (jointOf (jointC I))) (b, a) (b', a') =
                choi (c • (Λ + (r : ℂ) • N)) (b, a) (b', a') := by
            intro b b' a a'
            refine (choi_marginal0_jointOf (jointC I) b b' a a').trans ?_
            have h1 : ∀ x : X, jointC I ((b, x), a) ((b', x), a') = choi (I x) (b, a) (b', a') :=
              fun x => by rw [jointC_apply, if_pos rfl]
            rw [Finset.sum_congr rfl fun x _ => h1 x, ← hsum, choi_sum, Matrix.sum_apply]
          ext ⟨b, a⟩ ⟨b', a'⟩
          exact key b b' a a'
        · show marginal (B := ![B, X]) 1 (jointOf (jointC I)) =
            c • (measChannel E + (r : ℂ) • measChannel M)
          rw [measChannel_smul_add]
          have key1 : ∀ (x x' : X) (a a' : A),
              choi (marginal (B := ![B, X]) 1 (jointOf (jointC I))) (x, a) (x', a') =
                choi (measChannel fun x => c • (E x + (r : ℂ) • M x)) (x, a) (x', a') := by
            intro x x' a a'
            refine (choi_marginal1_jointOf (jointC I) x x' a a').trans ?_
            refine Eq.trans ?_ (choi_measChannel (fun x => c • (E x + (r : ℂ) • M x)) x x' a a').symm
            by_cases hxx : x = x'
            · subst hxx
              have h1 : ∀ b : B, jointC I ((b, x), a) ((b, x), a') = choi (I x) (b, a) (b, a') :=
                fun b => by rw [jointC_apply, if_pos rfl]
              rw [Finset.sum_congr rfl fun b _ => h1 b, if_pos rfl]
              exact hptr x a a'
            · have h1 : ∀ b : B, jointC I ((b, x), a) ((b, x'), a') = 0 :=
                fun b => by rw [jointC_apply, if_neg hxx]
              rw [Finset.sum_congr rfl fun b _ => h1 b, if_neg hxx, Finset.sum_const_zero]
          apply choi_inj
          have key : ∀ (x x' : X) (a a' : A),
              choi (marginal (B := ![B, X]) 1 (jointOf (jointC I))) (x, a) (x', a') =
                choi (measChannel fun x => c • (E x + (r : ℂ) • M x)) (x, a) (x', a') := by
            intro x x' a a'
            exact key1 x x' a a'
          ext ⟨x, a⟩ ⟨x', a'⟩
          exact key x x' a a'
  · rintro ⟨hr, N', hN', Θ, hΘ, hmarg⟩
    set c : ℂ := (1 + (r : ℂ))⁻¹ with hc
    have hc1 : c * (1 + (r : ℂ)) = 1 := inv_mul_cancel₀ (one_add_ne r hr)
    obtain ⟨N0, hN0⟩ : ∃ N0 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ, N0 = N' 0 := ⟨N' 0, rfl⟩
    obtain ⟨N1, hN1⟩ : ∃ N1 : Matrix A A ℂ →ₗ[ℂ] Matrix X X ℂ, N1 = N' 1 := ⟨N' 1, rfl⟩
    have hN0c : IsChannel N0 := by rw [hN0]; exact hN' 0
    have hN1c : IsChannel N1 := by rw [hN1]; exact hN' 1
    have hm0 : marginal (B := ![B, X]) 0 Θ = c • (Λ + (r : ℂ) • N0) := by
      rw [hN0]; exact hmarg 0
    have hm1 : marginal (B := ![B, X]) 1 Θ = c • (measChannel E + (r : ℂ) • N1) := by
      rw [hN1]; exact hmarg 1
    set M : X → Matrix A A ℂ := fun x => Matrix.of fun a a' => choi N1 (x, a') (x, a) with hMdef
    have hN1psd : (choi N1).PosSemidef := choi_psd_of_CP _ hN1c.1
    have hN1tp := ptrace_of_isTP _ hN1c.2
    have hMp : IsPOVM M := by
      constructor
      · intro x
        have h1 : (M x)ᵀ = (choi N1).submatrix (fun a => (x, a)) (fun a => (x, a)) := by
          ext a a'; rfl
        have h2 : ((M x)ᵀ).PosSemidef := by rw [h1]; exact hN1psd.submatrix _
        simpa using h2.transpose
      · ext a a'
        have h1 : ∑ x : X, M x a a' = ptraceLeft (choi N1) a' a := rfl
        rw [Matrix.sum_apply, h1, hN1tp, Matrix.one_apply, Matrix.one_apply]
        by_cases h : a' = a
        · subst h; rfl
        · rw [if_neg h, if_neg (Ne.symm h)]
    refine ⟨hr, N0, M, hN0c, hMp, ?_⟩
    set Cx : X → Matrix (B × A) (B × A) ℂ := fun x =>
      Matrix.of fun s s' => choi Θ (pj s.1 x, s.2) (pj s'.1 x, s'.2) with hCx
    have hCxpsd : ∀ x, (Cx x).PosSemidef := by
      intro x
      have : Cx x = (choi Θ).submatrix (fun s : B × A => (pj s.1 x, s.2))
          (fun s : B × A => (pj s.1 x, s.2)) := by ext s s'; rfl
      rw [this]
      exact (choi_psd_of_CP _ hΘ.1).submatrix _
    have hsumC : ∑ x, Cx x = choi (c • (Λ + (r : ℂ) • N0)) := by
      have key : ∀ (b b' : B) (a a' : A),
          (∑ x, Cx x) (b, a) (b', a') = choi (c • (Λ + (r : ℂ) • N0)) (b, a) (b', a') := by
        intro b b' a a'
        rw [Matrix.sum_apply, ← hm0]
        exact (choi_marginal0 Θ b b' a a').symm
      ext ⟨b, a⟩ ⟨b', a'⟩
      exact key b b' a a'
    have hsumI : ∑ x, choiInvP5 (Cx x) = c • (Λ + (r : ℂ) • N0) := by
      rw [choiInvP5_sum, hsumC, choiInvP5_choi]
    refine ⟨fun x => choiInvP5 (Cx x), fun x => CP_of_psd _ (hCxpsd x), ?_, hsumI, ?_⟩
    · rw [hsumI]; exact isTP_comb r hr Λ N0 hΛ.2 hN0c.2
    · intro x ρ
      rw [trace_choiInvP5, trace_mul_eq]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
      congr 1
      have h1 : ptraceLeft (Cx x) a a' = choi (marginal (B := ![B, X]) 1 Θ) (x, a) (x, a') :=
        (choi_marginal1 Θ x x a a').symm
      rw [h1, hm1]
      show ((c • (measChannel E + (r : ℂ) • N1)) (Matrix.single a a' 1)) x x =
        (c • (E x + (r : ℂ) • M x)) a' a
      rw [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, Matrix.smul_apply,
        Matrix.add_apply, Matrix.smul_apply, measChannel_apply', if_pos rfl, trace_mul_single',
        Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply]
      rfl

/-- A channel into a classical register `X` yields the POVM `x ↦ (Φ^†(|x⟩⟨x|))`. -/
private lemma povm_of_channel {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix X X ℂ) (hΦ : IsChannel Φ) :
    IsPOVM (fun x => Matrix.of fun a a' => choi Φ (x, a') (x, a)) := by
  have hpsd : (choi Φ).PosSemidef := choi_psd_of_CP _ hΦ.1
  have htp := ptrace_of_isTP _ hΦ.2
  constructor
  · intro x
    have h1 : (Matrix.of fun a a' => choi Φ (x, a') (x, a))ᵀ =
        (choi Φ).submatrix (fun a => (x, a)) (fun a => (x, a)) := by
      ext a a'; rfl
    have h2 : ((Matrix.of fun a a' => choi Φ (x, a') (x, a))ᵀ).PosSemidef := by
      rw [h1]; exact hpsd.submatrix _
    simpa using h2.transpose
  · ext a a'
    have h1 : ∑ x : X, (Matrix.of fun a a' => choi Φ (x, a') (x, a)) a a' =
        ptraceLeft (choi Φ) a' a := rfl
    rw [Matrix.sum_apply, h1, htp, Matrix.one_apply, Matrix.one_apply]
    by_cases h : a' = a
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]

/-- Part 2: the POVM-pair RoI equals the RoI of `(Γ^E, Γ^F)`. -/
private lemma part2 {A X Y : Type} [Fintype A] [DecidableEq A]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (E : X → Matrix A A ℂ) (hE : IsPOVM E) (F : Y → Matrix A A ℂ) (hF : IsPOVM F) :
    RoIPOVM E F = RoI (pairFam (measChannel E) (measChannel F)) := by
  unfold RoIPOVM RoI
  congr 1
  ext r
  constructor
  · rintro ⟨hr, M, N, hM, hN, G, hG, hG1, hG2⟩
    set c : ℂ := (1 + (r : ℂ))⁻¹ with hc
    refine ⟨hr, pairFam (measChannel M) (measChannel N),
      Fin.forall_fin_two.mpr ⟨isChannel_measChannel M hM, isChannel_measChannel N hN⟩, ?_⟩
    have hGc := isChannel_measChannel G hG
    refine ⟨jointOf (choi (measChannel G)), ⟨isCP_jointOf _ (choi_psd_of_CP _ hGc.1),
      isTP_jointOf _ ?_⟩, ?_⟩
    · intro a a'
      have h1 : ∀ (x : X) (y : Y), choi (measChannel G) ((x, y), a) ((x, y), a') = G (x, y) a' a :=
        fun x y => by rw [choi_measChannel, if_pos rfl]
      rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => h1 x y]
      have h2 : ∑ x : X, ∑ y : Y, G (x, y) a' a = (∑ p, G p) a' a := by
        rw [Matrix.sum_apply, Fintype.sum_prod_type]
      rw [h2, hG.2, Matrix.one_apply, Matrix.one_apply]
      by_cases haa : a' = a
      · subst haa; rfl
      · rw [if_neg haa, if_neg (Ne.symm haa)]
    · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · show marginal (B := ![X, Y]) 0 (jointOf (choi (measChannel G))) =
          c • (measChannel E + (r : ℂ) • measChannel M)
        rw [measChannel_smul_add]
        apply choi_inj
        have key : ∀ (x x' : X) (a a' : A),
            choi (marginal (B := ![X, Y]) 0 (jointOf (choi (measChannel G)))) (x, a) (x', a') =
              choi (measChannel fun x => c • (E x + (r : ℂ) • M x)) (x, a) (x', a') := by
          intro x x' a a'
          refine (choi_marginal0_jointOf _ x x' a a').trans ?_
          refine Eq.trans ?_ (choi_measChannel (fun x => c • (E x + (r : ℂ) • M x)) x x' a a').symm
          by_cases hxx : x = x'
          · subst hxx
            have h1 : ∀ y : Y, choi (measChannel G) ((x, y), a) ((x, y), a') = G (x, y) a' a :=
              fun y => by rw [choi_measChannel, if_pos rfl]
            rw [Finset.sum_congr rfl fun y _ => h1 y, if_pos rfl]
            have h2 := congrArg (fun m => m a' a) (hG1 x)
            simp only [Matrix.sum_apply] at h2
            exact h2
          · have h1 : ∀ y : Y, choi (measChannel G) ((x, y), a) ((x', y), a') = 0 := by
              intro y
              rw [choi_measChannel, if_neg]
              intro h; exact hxx (Prod.mk.inj h).1
            rw [Finset.sum_congr rfl fun y _ => h1 y, if_neg hxx, Finset.sum_const_zero]
        ext ⟨x, a⟩ ⟨x', a'⟩
        exact key x x' a a'
      · show marginal (B := ![X, Y]) 1 (jointOf (choi (measChannel G))) =
          c • (measChannel F + (r : ℂ) • measChannel N)
        rw [measChannel_smul_add]
        apply choi_inj
        have key : ∀ (y y' : Y) (a a' : A),
            choi (marginal (B := ![X, Y]) 1 (jointOf (choi (measChannel G)))) (y, a) (y', a') =
              choi (measChannel fun y => c • (F y + (r : ℂ) • N y)) (y, a) (y', a') := by
          intro y y' a a'
          refine (choi_marginal1_jointOf _ y y' a a').trans ?_
          refine Eq.trans ?_ (choi_measChannel (fun y => c • (F y + (r : ℂ) • N y)) y y' a a').symm
          by_cases hyy : y = y'
          · subst hyy
            have h1 : ∀ x : X, choi (measChannel G) ((x, y), a) ((x, y), a') = G (x, y) a' a :=
              fun x => by rw [choi_measChannel, if_pos rfl]
            rw [Finset.sum_congr rfl fun x _ => h1 x, if_pos rfl]
            have h2 := congrArg (fun m => m a' a) (hG2 y)
            simp only [Matrix.sum_apply] at h2
            exact h2
          · have h1 : ∀ x : X, choi (measChannel G) ((x, y), a) ((x, y'), a') = 0 := by
              intro x
              rw [choi_measChannel, if_neg]
              intro h; exact hyy (Prod.mk.inj h).2
            rw [Finset.sum_congr rfl fun x _ => h1 x, if_neg hyy, Finset.sum_const_zero]
        ext ⟨y, a⟩ ⟨y', a'⟩
        exact key y y' a a'
  · rintro ⟨hr, N', hN', Θ, hΘ, hmarg⟩
    set c : ℂ := (1 + (r : ℂ))⁻¹ with hc
    obtain ⟨N0, hN0⟩ : ∃ N0 : Matrix A A ℂ →ₗ[ℂ] Matrix X X ℂ, N0 = N' 0 := ⟨N' 0, rfl⟩
    obtain ⟨N1, hN1⟩ : ∃ N1 : Matrix A A ℂ →ₗ[ℂ] Matrix Y Y ℂ, N1 = N' 1 := ⟨N' 1, rfl⟩
    have hN0c : IsChannel N0 := by rw [hN0]; exact hN' 0
    have hN1c : IsChannel N1 := by rw [hN1]; exact hN' 1
    have hm0 : marginal (B := ![X, Y]) 0 Θ = c • (measChannel E + (r : ℂ) • N0) := by
      rw [hN0]; exact hmarg 0
    have hm1 : marginal (B := ![X, Y]) 1 Θ = c • (measChannel F + (r : ℂ) • N1) := by
      rw [hN1]; exact hmarg 1
    set M : X → Matrix A A ℂ := fun x => Matrix.of fun a a' => choi N0 (x, a') (x, a) with hMdef
    set N : Y → Matrix A A ℂ := fun y => Matrix.of fun a a' => choi N1 (y, a') (y, a) with hNdef
    set G : X × Y → Matrix A A ℂ := fun p =>
      Matrix.of fun a a' => choi Θ (pj p.1 p.2, a') (pj p.1 p.2, a) with hGdef
    have hpsd : (choi Θ).PosSemidef := choi_psd_of_CP _ hΘ.1
    have htp := ptrace_of_isTP _ hΘ.2
    have hGp : IsPOVM G := by
      constructor
      · intro p
        have h1 : (G p)ᵀ = (choi Θ).submatrix (fun a => (pj p.1 p.2, a))
            (fun a => (pj p.1 p.2, a)) := by ext a a'; rfl
        have h2 : ((G p)ᵀ).PosSemidef := by rw [h1]; exact hpsd.submatrix _
        simpa using h2.transpose
      · ext a a'
        have h1 : ∑ p, G p a a' = ptraceLeft (choi Θ) a' a := by
          rw [Fintype.sum_prod_type]
          simp only [ptraceLeft, Matrix.of_apply]
          rw [sum_pair]
          rfl
        rw [Matrix.sum_apply, h1, htp, Matrix.one_apply, Matrix.one_apply]
        by_cases h : a' = a
        · subst h; rfl
        · rw [if_neg h, if_neg (Ne.symm h)]
    refine ⟨hr, M, N, povm_of_channel N0 hN0c, povm_of_channel N1 hN1c, G, hGp, ?_, ?_⟩
    · intro x
      ext a a'
      rw [Matrix.sum_apply]
      have h1 : ∑ y : Y, G (x, y) a a' = choi (marginal (B := ![X, Y]) 0 Θ) (x, a') (x, a) :=
        (choi_marginal0 Θ x x a' a).symm
      rw [h1, hm0]
      show ((c • (measChannel E + (r : ℂ) • N0)) (Matrix.single a' a 1)) x x =
        (c • (E x + (r : ℂ) • M x)) a a'
      rw [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, Matrix.smul_apply,
        Matrix.add_apply, Matrix.smul_apply, measChannel_apply', if_pos rfl, trace_mul_single',
        Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply]
      rfl
    · intro y
      ext a a'
      rw [Matrix.sum_apply]
      have h1 : ∑ x : X, G (x, y) a a' = choi (marginal (B := ![X, Y]) 1 Θ) (y, a') (y, a) :=
        (choi_marginal1 Θ y y a' a).symm
      rw [h1, hm1]
      show ((c • (measChannel F + (r : ℂ) • N1)) (Matrix.single a' a 1)) y y =
        (c • (F y + (r : ℂ) • N y)) a a'
      rw [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, Matrix.smul_apply,
        Matrix.add_apply, Matrix.smul_apply, measChannel_apply', if_pos rfl, trace_mul_single',
        Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply]
      rfl

theorem solution {A B X Y : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (Λ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΛ : IsChannel Λ)
    (E : X → Matrix A A ℂ) (hE : IsPOVM E) (F : Y → Matrix A A ℂ) (hF : IsPOVM F) :
    RoIChannelPOVM Λ E = RoI (pairFam Λ (measChannel E)) ∧
      RoIPOVM E F = RoI (pairFam (measChannel E) (measChannel F)) :=
  ⟨part1 Λ hΛ E hE, part2 E hE F hF⟩
