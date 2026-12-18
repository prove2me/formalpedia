-- Prove2me | solution 1 for IncompatRoI.proposition_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:27:02.788126+00:00
-- url     : https://prove2.me/submissions/d7e10630-edcd-448d-8ff5-b4910b83eb07

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness
import Theorems.hex_31.hex_3b.Thm_HKOT23_LocalTraceNorm_hermitian_traceNorm_triangle
import Theorems.hex_82.hex_89.Thm_HKOT23_LocalTraceNorm_trace_pairing_contraction
import Theorems.hex_57.hex_6c.Thm_FamousTheorems_sion_minimax_theorem

open scoped Matrix ComplexOrder MatrixOrder Kronecker

open IncompatRoI

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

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

namespace T1W

section CPkit
variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

/-- conjugation `ρ ↦ W ρ W†` -/
noncomputable def conjMap (W : Matrix B A ℂ) : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun ρ := W * ρ * Wᴴ
  map_add' ρ σ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c ρ := by simp

lemma conjMap_apply (W : Matrix B A ℂ) (ρ : Matrix A A ℂ) : conjMap W ρ = W * ρ * Wᴴ := rfl

lemma star_ite' (p : Prop) [Decidable p] (a : ℂ) :
    star (if p then a else 0) = if p then star a else 0 := by
  split_ifs <;> simp

lemma ampliate_conj (R : Type) [Fintype R] [DecidableEq R] (W : Matrix B A ℂ)
    (X : Matrix (A × R) (A × R) ℂ) :
    ampliate R (conjMap W) X = (W ⊗ₖ (1 : Matrix R R ℂ)) * X * (W ⊗ₖ (1 : Matrix R R ℂ))ᴴ := by
  ext ⟨b, r⟩ ⟨b', r'⟩
  simp only [ampliate, conjMap_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, LinearMap.coe_mk,
    AddHom.coe_mk]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, if_true, star_ite', star_one, star_zero, Finset.sum_mul]

lemma isCP_conj (W : Matrix B A ℂ) : IsCP (conjMap W) := by
  intro k X hX
  rw [ampliate_conj]
  exact hX.mul_mul_conjTranspose_same _

lemma ampliate_comp (R : Type) (Φ : Matrix B B ℂ →ₗ[ℂ] Matrix C C ℂ)
    (Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (X : Matrix (A × R) (A × R) ℂ) :
    ampliate R (Φ.comp Ψ) X = ampliate R Φ (ampliate R Ψ X) := by
  ext p q
  simp only [ampliate, Matrix.of_apply, LinearMap.coe_comp, Function.comp_apply]
  congr 2

lemma isCP_comp (Φ : Matrix B B ℂ →ₗ[ℂ] Matrix C C ℂ) (Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hΦ : IsCP Φ) (hΨ : IsCP Ψ) : IsCP (Φ.comp Ψ) := by
  intro k X hX
  rw [ampliate_comp]
  exact hΦ k _ (hΨ k X hX)

lemma ampliate_add (R : Type) (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (X : Matrix (A × R) (A × R) ℂ) :
    ampliate R (Φ + Ψ) X = ampliate R Φ X + ampliate R Ψ X := by
  ext p q; simp [ampliate]

lemma ampliate_smul (R : Type) (c : ℂ) (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (X : Matrix (A × R) (A × R) ℂ) :
    ampliate R (c • Φ) X = c • ampliate R Φ X := by
  ext p q; simp [ampliate]

lemma ampliate_sub (R : Type) (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (X : Matrix (A × R) (A × R) ℂ) :
    ampliate R (Φ - Ψ) X = ampliate R Φ X - ampliate R Ψ X := by
  ext p q; simp [ampliate]

lemma isCP_add (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΦ : IsCP Φ) (hΨ : IsCP Ψ) :
    IsCP (Φ + Ψ) := by
  intro k X hX
  rw [ampliate_add]
  exact (hΦ k X hX).add (hΨ k X hX)

lemma isCP_smul (c : ℝ) (hc : 0 ≤ c) (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΦ : IsCP Φ) :
    IsCP ((c : ℂ) • Φ) := by
  intro k X hX
  rw [ampliate_smul]
  exact (hΦ k X hX).smul (by exact_mod_cast hc)

lemma isCP_zero : IsCP (0 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) := by
  intro k X hX
  have : ampliate (Fin k) (⇑(0 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)) X = 0 := by
    ext p q; simp [ampliate]
  rw [this]; exact Matrix.PosSemidef.zero

lemma isCP_sum {ι : Type} (s : Finset ι) (Φ : ι → (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ))
    (hΦ : ∀ i ∈ s, IsCP (Φ i)) : IsCP (∑ i ∈ s, Φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isCP_zero (A := A) (B := B))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isCP_add _ _ (hΦ a (Finset.mem_insert_self a s))
      (ih fun i hi => hΦ i (Finset.mem_insert_of_mem hi))

end CPkit


section Diamond
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

lemma tn_nonneg {m : Type} [Fintype m] [DecidableEq m] (M : Matrix m m ℂ) :
    0 ≤ WildeQIT.traceNorm M := by
  unfold WildeQIT.traceNorm
  have h : (CFC.sqrt (Mᴴ * M)).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  exact (Complex.nonneg_iff.mp h.trace_nonneg).1

lemma tn_psd {m : Type} [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) (hX : X.PosSemidef) :
    WildeQIT.traceNorm X = X.trace.re := by
  unfold WildeQIT.traceNorm
  rw [hX.1.eq, CFC.sqrt_mul_self X (Matrix.nonneg_iff_posSemidef.mpr hX)]

lemma tn_neg {m : Type} [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) :
    WildeQIT.traceNorm (-X) = WildeQIT.traceNorm X := by
  unfold WildeQIT.traceNorm
  rw [Matrix.conjTranspose_neg, neg_mul_neg]

lemma diamond_neg (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : diamondNorm (-Φ) = diamondNorm Φ := by
  unfold diamondNorm
  congr 1
  ext t
  constructor
  · rintro ⟨k, ρ, hρ, rfl⟩
    refine ⟨k, ρ, hρ, ?_⟩
    have : ampliate (Fin k) (⇑(-Φ)) ρ = -ampliate (Fin k) Φ ρ := by ext p q; simp [ampliate]
    rw [this, tn_neg]
  · rintro ⟨k, ρ, hρ, rfl⟩
    refine ⟨k, ρ, hρ, ?_⟩
    have : ampliate (Fin k) (⇑(-Φ)) ρ = -ampliate (Fin k) Φ ρ := by ext p q; simp [ampliate]
    rw [this, tn_neg]

lemma diamond_nonneg (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : 0 ≤ diamondNorm Φ := by
  unfold diamondNorm
  apply Real.sSup_nonneg
  rintro t ⟨k, ρ, _, rfl⟩
  exact tn_nonneg _

lemma trace_ampliate (R : Type) [Fintype R] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΦ : IsTP Φ)
    (X : Matrix (A × R) (A × R) ℂ) : (ampliate R Φ X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, ampliate, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have := hΦ (Matrix.of fun a a' => X (a, r) (a', r))
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply] at this
  exact this

lemma diamond_smul_sub_le (Λ N : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΛ : IsChannel Λ)
    (hN : IsChannel N) (c : ℝ) (hc : 0 ≤ c) :
    diamondNorm ((c : ℂ) • (Λ - N)) ≤ 2 * c := by
  unfold diamondNorm
  apply Real.sSup_le _ (by linarith)
  rintro t ⟨k, ρ, hρ, rfl⟩
  rw [ampliate_smul, ampliate_sub, smul_sub]
  have h1 := hΛ.1 k ρ hρ.1
  have h2 := hN.1 k ρ hρ.1
  have hc' : (0 : ℂ) ≤ (c : ℂ) := by exact_mod_cast hc
  have p1 := h1.smul hc'
  have p2 := h2.smul hc'
  have tri := HKOT23.LocalTraceNorm.hermitian_traceNorm_triangle _ _ p1.1 p2.1.neg
  rw [← sub_eq_add_neg, tn_neg, tn_psd _ p1, tn_psd _ p2, Matrix.trace_smul, Matrix.trace_smul,
    trace_ampliate _ _ hΛ.2, trace_ampliate _ _ hN.2, hρ.2] at tri
  simp only [smul_eq_mul, mul_one, Complex.ofReal_re] at tri
  linarith

end Diamond


section Marg
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
variable {n : ℕ} {B : Fin n → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]

/-- the swap involution on one coordinate -/
def swapAt (i : Fin n) (b c : B i) : ((j : Fin n) → B j) ≃ ((j : Fin n) → B j) where
  toFun x := Function.update x i (Equiv.swap b c (x i))
  invFun x := Function.update x i (Equiv.swap b c (x i))
  left_inv x := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  right_inv x := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]

noncomputable def Vz (i : Fin n) (z : (j : Fin n) → B j) : Matrix (B i) ((j : Fin n) → B j) ℂ :=
  fun b y => if y = Function.update z i b then 1 else 0

lemma conj_Vz_apply (i : Fin n) (z : (j : Fin n) → B j)
    (M : Matrix ((j : Fin n) → B j) ((j : Fin n) → B j) ℂ) (b b' : B i) :
    conjMap (Vz i z) M b b' = M (Function.update z i b) (Function.update z i b') := by
  simp only [conjMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Vz, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, star_ite', star_one, star_zero,
    mul_ite, mul_one, mul_zero]

lemma ptraceExcept_eq_sum (i : Fin n) (b0 : B i) :
    ptraceExcept i = ∑ z ∈ Finset.univ.filter (fun z : (j : Fin n) → B j => z i = b0),
      conjMap (Vz i z) := by
  apply LinearMap.ext; intro M
  ext b b'
  rw [LinearMap.sum_apply, Matrix.sum_apply]
  simp only [conj_Vz_apply]
  change (∑ x : ((j : Fin n) → B j), if x i = b then M x (Function.update x i b') else 0) = _
  rw [Finset.sum_filter]
  rw [← (swapAt i b b0).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [swapAt, Equiv.coe_fn_mk, Function.update_self, Function.update_idem]
  by_cases hx : x i = b0
  · have h1 : Equiv.swap b b0 (x i) = b := by rw [hx]; exact Equiv.swap_apply_right b b0
    rw [if_pos h1, if_pos hx, h1]
  · have h1 : Equiv.swap b b0 (x i) ≠ b := by
      rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]; exact hx
    rw [if_neg h1, if_neg hx]

lemma isChannel_marginal (Θ : Matrix A A ℂ →ₗ[ℂ] Matrix ((j : Fin n) → B j) ((j : Fin n) → B j) ℂ)
    (hΘ : IsChannel Θ) (i : Fin n) : IsChannel (marginal i Θ) := by
  have hne : Nonempty (B i) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hE : IsEmpty ((j : Fin n) → B j) := ⟨fun x => h.false (x i)⟩
    have h1 := hΘ.2 (1 : Matrix A A ℂ)
    rw [Matrix.trace_one] at h1
    have h2 : (Θ 1).trace = 0 := by simp [Matrix.trace]
    rw [h2] at h1
    have : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact this h1.symm
  obtain ⟨b0⟩ := hne
  refine ⟨?_, ?_⟩
  · unfold marginal
    rw [ptraceExcept_eq_sum i b0]
    exact isCP_comp _ _ (isCP_sum _ _ fun z _ => isCP_conj _) hΘ.1
  · intro ρ
    unfold marginal
    rw [LinearMap.comp_apply, ← hΘ.2 ρ]
    simp only [Matrix.trace, Matrix.diag]
    change (∑ b : B i, ∑ x : ((j : Fin n) → B j),
      if x i = b then (Θ ρ) x (Function.update x i b) else 0) = _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_ite_eq]
    simp

end Marg


section Joint
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
variable {n : ℕ} {B : Fin n → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]

/-- embedding of factor `i` next to the reference configuration `b0` -/
noncomputable def Wemb (b0 : (j : Fin n) → B j) (i : Fin n) : Matrix ((j : Fin n) → B j) (B i) ℂ :=
  fun x u => if x = Function.update b0 i u then 1 else 0

lemma sum_upd (b0 : (j : Fin n) → B j) (i : Fin n) (x : (j : Fin n) → B j) (g : B i → ℂ) :
    (∑ u, if x = Function.update b0 i u then g u else 0) =
      if x = Function.update b0 i (x i) then g (x i) else 0 := by
  rw [Finset.sum_eq_single (x i)]
  · intro u _ hu
    rw [if_neg]
    intro h; apply hu; rw [h]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma conjW_apply (b0 : (j : Fin n) → B j) (i : Fin n) (M : Matrix (B i) (B i) ℂ)
    (x y : (j : Fin n) → B j) :
    conjMap (Wemb b0 i) M x y = if x = Function.update b0 i (x i) then
      (if y = Function.update b0 i (y i) then M (x i) (y i) else 0) else 0 := by
  simp only [conjMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Wemb, ite_mul, one_mul,
    zero_mul, star_ite', star_one, star_zero, mul_ite, mul_one, mul_zero]
  have : ∀ u', (∑ u, if x = Function.update b0 i u then M u u' else 0) =
      if x = Function.update b0 i (x i) then M (x i) u' else 0 := fun u' => sum_upd b0 i x _
  simp only [this]
  rw [sum_upd b0 i y (fun u' => if x = Function.update b0 i (x i) then M (x i) u' else 0)]
  split_ifs <;> rfl

lemma sum_upd_all (b0 : (j : Fin n) → B j) (i : Fin n) (f : B i → ℂ) :
    (∑ x : (j : Fin n) → B j, if x = Function.update b0 i (x i) then f (x i) else 0) = ∑ u, f u := by
  have : ∀ x : (j : Fin n) → B j, (if x = Function.update b0 i (x i) then f (x i) else 0) =
      ∑ u, if x = Function.update b0 i u then f u else 0 := fun x => (sum_upd b0 i x f).symm
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_ite_eq']
  simp

lemma ptrace_conjW_same (b0 : (j : Fin n) → B j) (l : Fin n) (M : Matrix (B l) (B l) ℂ) :
    ptraceExcept l (conjMap (Wemb b0 l) M) = M := by
  ext b b'
  change (∑ x : ((j : Fin n) → B j), if x l = b then
    conjMap (Wemb b0 l) M x (Function.update x l b') else 0) = _
  simp only [conjW_apply, Function.update_self]
  rw [Finset.sum_eq_single (Function.update b0 l b)]
  · simp
  · intro x _ hx
    by_cases h1 : x l = b
    · rw [if_pos h1, if_neg]
      intro h2; apply hx; rw [h2, h1]
    · rw [if_neg h1]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma ptrace_conjW_other (b0 : (j : Fin n) → B j) (i l : Fin n) (hil : i ≠ l)
    (M : Matrix (B i) (B i) ℂ) :
    ptraceExcept l (conjMap (Wemb b0 i) M) = M.trace • Matrix.single (b0 l) (b0 l) (1 : ℂ) := by
  ext b b'
  change (∑ x : ((j : Fin n) → B j), if x l = b then
    conjMap (Wemb b0 i) M x (Function.update x l b') else 0) = _
  simp only [conjW_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  have hli : l ≠ i := Ne.symm hil
  have key : ∀ x : (j : Fin n) → B j, (if x l = b then (if x = Function.update b0 i (x i) then
      (if Function.update x l b' = Function.update b0 i ((Function.update x l b') i) then
        M (x i) ((Function.update x l b') i) else 0) else 0) else 0) =
      if b0 l = b ∧ b0 l = b' then
        (if x = Function.update b0 i (x i) then M (x i) (x i) else 0) else 0 := by
    intro x
    rw [Function.update_of_ne hil]
    by_cases hx : x = Function.update b0 i (x i)
    · have hxl : x l = b0 l := by rw [hx, Function.update_of_ne hli]
      by_cases hb : b0 l = b ∧ b0 l = b'
      · obtain ⟨h1, h2⟩ := hb
        have e : Function.update x l b' = x := by rw [← h2, ← hxl]; simp
        simp only [if_pos (show x l = b by rw [hxl, h1]), if_pos hx, e,
          if_pos (show b0 l = b ∧ b0 l = b' from ⟨h1, h2⟩)]
      · rw [if_neg hb]
        by_cases h1 : x l = b
        · rw [if_pos h1, if_pos hx, if_neg]
          intro h3
          apply hb
          refine ⟨by rw [← hxl, h1], ?_⟩
          have := congrFun h3 l
          rw [Function.update_self, Function.update_of_ne hli] at this
          exact this.symm
        · rw [if_neg h1]
    · rw [if_neg hx]
      split_ifs <;> rfl
  simp only [key]
  by_cases hb : b0 l = b ∧ b0 l = b'
  · simp only [if_pos hb]
    rw [sum_upd_all b0 i (fun u => M u u)]
    simp [Matrix.trace]
  · simp only [if_neg hb, Finset.sum_const_zero]

end Joint


section Joint2
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
variable {n : ℕ} {B : Fin n → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]

/-- replacement channel onto the basis state `c` -/
noncomputable def repl {C : Type} [Fintype C] [DecidableEq C] (c : C) :
    Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ :=
  ∑ a, conjMap (Matrix.single c a (1 : ℂ))

lemma repl_apply {C : Type} [Fintype C] [DecidableEq C] (c : C) (ρ : Matrix A A ℂ) :
    repl c ρ = ρ.trace • Matrix.single c c (1 : ℂ) := by
  rw [repl, LinearMap.sum_apply]
  ext x y
  rw [Matrix.sum_apply]
  simp only [conjMap_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag]
  by_cases hx : c = x
  · by_cases hy : c = y
    · subst hx; subst hy; simp
    · simp [hy]
  · simp [hx]

lemma isChannel_repl {C : Type} [Fintype C] [DecidableEq C] (c : C) :
    IsChannel (repl (A := A) c) := by
  refine ⟨isCP_sum _ _ (fun a _ => isCP_conj _), fun ρ => ?_⟩
  rw [repl_apply, Matrix.trace_smul]
  simp [Matrix.trace, Matrix.single_apply]

lemma ptrace_repl (b0 : (j : Fin n) → B j) (l : Fin n) (ρ : Matrix A A ℂ) :
    ptraceExcept l (repl b0 ρ) = repl (b0 l) ρ := by
  rw [repl_apply, repl_apply]
  ext b b'
  change (∑ x : ((j : Fin n) → B j), if x l = b then
    (ρ.trace • Matrix.single b0 b0 (1 : ℂ)) x (Function.update x l b') else 0) = _
  simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single b0]
  · by_cases h1 : b0 l = b
    · rw [if_pos h1]
      by_cases h2 : b0 l = b'
      · rw [if_pos ⟨rfl, by rw [← h2]; simp⟩, if_pos ⟨h1, h2⟩]
      · rw [if_neg, if_neg]
        · intro h; exact h2 h.2
        · intro h; apply h2; have := congrFun h.2 l; rw [Function.update_self] at this; exact this
    · rw [if_neg h1, if_neg]; intro h; exact h1 h.1
  · intro x _ hx
    split_ifs with h1 h2
    · exact absurd h2.1.symm hx
    · rfl
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Wemb_isometry (b0 : (j : Fin n) → B j) (i : Fin n) :
    (Wemb b0 i)ᴴ * Wemb b0 i = 1 := by
  ext u u'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Wemb, star_ite', star_one, star_zero,
    mul_ite, ite_mul, one_mul, zero_mul, mul_one, mul_zero, Matrix.one_apply]
  rw [Finset.sum_eq_single (Function.update b0 i u)]
  · simp only [if_true]
    by_cases h : u = u'
    · subst h; simp
    · rw [if_neg, if_neg h]
      intro h2; apply h
      have := congrFun h2 i
      simpa using this
  · intro x _ hx; rw [if_neg hx]; split_ifs <;> rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- the joint channel `(1/(n+1)) (Σ_i Λ_i ⊗ |b0⟩⟨b0|_{-i} + |b0⟩⟨b0| Tr)` -/
noncomputable def Theta0 (b0 : (j : Fin n) → B j)
    (Λ : (i : Fin n) → (Matrix A A ℂ →ₗ[ℂ] Matrix (B i) (B i) ℂ)) :
    Matrix A A ℂ →ₗ[ℂ] Matrix ((j : Fin n) → B j) ((j : Fin n) → B j) ℂ :=
  ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) • (∑ i, (conjMap (Wemb b0 i)).comp (Λ i) + repl b0)

lemma isChannel_Theta0 (b0 : (j : Fin n) → B j)
    (Λ : (i : Fin n) → (Matrix A A ℂ →ₗ[ℂ] Matrix (B i) (B i) ℂ)) (hΛ : ∀ i, IsChannel (Λ i)) :
    IsChannel (Theta0 b0 Λ) := by
  refine ⟨?_, ?_⟩
  · unfold Theta0
    apply isCP_smul _ (by positivity)
    exact isCP_add _ _ (isCP_sum _ _ fun i _ => isCP_comp _ _ (isCP_conj _) (hΛ i).1)
      (isChannel_repl b0).1
  · intro ρ
    unfold Theta0
    rw [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sum_apply, Matrix.trace_smul,
      Matrix.trace_add, Matrix.trace_sum, (isChannel_repl b0).2 ρ]
    have h : ∀ i, (((conjMap (Wemb b0 i)).comp (Λ i)) ρ).trace = ρ.trace := by
      intro i
      rw [LinearMap.comp_apply, conjMap_apply, Matrix.trace_mul_cycle,
        Wemb_isometry, Matrix.one_mul, (hΛ i).2 ρ]
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [nsmul_eq_mul]
    push_cast
    field_simp

lemma marginal_Theta0 (b0 : (j : Fin n) → B j)
    (Λ : (i : Fin n) → (Matrix A A ℂ →ₗ[ℂ] Matrix (B i) (B i) ℂ)) (hΛ : ∀ i, IsChannel (Λ i))
    (l : Fin n) :
    marginal l (Theta0 b0 Λ) =
      ((1 + (((n : ℝ)) : ℂ))⁻¹) • (Λ l + (((n : ℝ)) : ℂ) • repl (b0 l)) := by
  apply LinearMap.ext; intro ρ
  unfold marginal Theta0
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sum_apply,
    map_smul, map_add, map_sum]
  simp only [LinearMap.comp_apply]
  rw [ptrace_repl, ← Finset.add_sum_erase _ _ (Finset.mem_univ l), ptrace_conjW_same]
  have h : ∀ i ∈ Finset.univ.erase l,
      ptraceExcept l (conjMap (Wemb b0 i) (Λ i ρ)) = repl (b0 l) ρ := by
    intro i hi
    rw [ptrace_conjW_other b0 i l (Finset.ne_of_mem_erase hi), (hΛ i).2 ρ, ← repl_apply]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ l),
    Finset.card_univ, Fintype.card_fin]
  rw [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply]
  have hn : 1 ≤ n := by have := l.2; omega
  have e1 : (n - 1) • repl (b0 l) ρ + repl (b0 l) ρ = (((n : ℝ)) : ℂ) • repl (A := A) (b0 l) ρ := by
    rw [← succ_nsmul, Nat.sub_add_cancel hn, ← Nat.cast_smul_eq_nsmul ℂ]
    simp
  rw [add_assoc, e1]
  congr 1
  push_cast
  rw [one_div, add_comm]

end Joint2


end T1W

lemma nonempty_of_channel' {A C : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype C]
    [DecidableEq C] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ) (hΦ : IsChannel Φ) : Nonempty C := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 := hΦ.2 (1 : Matrix A A ℂ)
  rw [Matrix.trace_one] at h1
  have h2 : (Φ 1).trace = 0 := by simp [Matrix.trace]
  rw [h2] at h1
  have : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact this h1.symm


namespace FCK
open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A functional calculus for Hermitian matrices through the spectral decomposition. -/
noncomputable def fc {H : Matrix n n ℂ} (hH : H.IsHermitian) (φ : ℝ → ℝ) : Matrix n n ℂ :=
  (hH.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun i => ((φ (hH.eigenvalues i) : ℝ) : ℂ)) *
    star (hH.eigenvectorUnitary : Matrix n n ℂ)

lemma fc_mul {H : Matrix n n ℂ} (hH : H.IsHermitian) (φ ψ : ℝ → ℝ) :
    fc hH φ * fc hH ψ = fc hH (fun t => φ t * ψ t) := by
  have hU : star (hH.eigenvectorUnitary : Matrix n n ℂ) * (hH.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self _
  unfold fc
  calc (hH.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun i => ((φ (hH.eigenvalues i) : ℝ) : ℂ)) *
        star (hH.eigenvectorUnitary : Matrix n n ℂ) *
      ((hH.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun i => ((ψ (hH.eigenvalues i) : ℝ) : ℂ)) *
        star (hH.eigenvectorUnitary : Matrix n n ℂ))
      = (hH.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun i => ((φ (hH.eigenvalues i) : ℝ) : ℂ)) *
        (star (hH.eigenvectorUnitary : Matrix n n ℂ) * (hH.eigenvectorUnitary : Matrix n n ℂ)) *
        diagonal (fun i => ((ψ (hH.eigenvalues i) : ℝ) : ℂ)) *
        star (hH.eigenvectorUnitary : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hU, Matrix.mul_one, Matrix.mul_assoc _ (diagonal _) (diagonal _), diagonal_mul_diagonal]
        congr 3
        funext i
        push_cast
        ring

lemma fc_id {H : Matrix n n ℂ} (hH : H.IsHermitian) : fc hH (fun t => t) = H := by
  have := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at this
  unfold fc
  exact this.symm

lemma fc_one {H : Matrix n n ℂ} (hH : H.IsHermitian) : fc hH (fun _ => 1) = 1 := by
  have hU : (hH.eigenvectorUnitary : Matrix n n ℂ) * star (hH.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_mul_star_self _
  unfold fc
  simp only [Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one]
  exact hU


lemma fc_herm {H : Matrix n n ℂ} (hH : H.IsHermitian) (φ : ℝ → ℝ) : (fc hH φ)ᴴ = fc hH φ := by
  have hd : (diagonal (fun i => ((φ (hH.eigenvalues i) : ℝ) : ℂ)))ᴴ =
      diagonal (fun i => ((φ (hH.eigenvalues i) : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp
  unfold fc
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hd, Matrix.mul_assoc]

lemma fc_psd {H : Matrix n n ℂ} (hH : H.IsHermitian) (φ : ℝ → ℝ)
    (hφ : ∀ i, 0 ≤ φ (hH.eigenvalues i)) : (fc hH φ).PosSemidef := by
  unfold fc
  have hD : (diagonal (fun i => ((φ (hH.eigenvalues i) : ℝ) : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal (by intro i; simp only [Pi.zero_apply]; exact_mod_cast hφ i)
  have := hD.mul_mul_conjTranspose_same (hH.eigenvectorUnitary : Matrix n n ℂ)
  rwa [← Matrix.star_eq_conjTranspose] at this

lemma fc_sub {H : Matrix n n ℂ} (hH : H.IsHermitian) (φ ψ : ℝ → ℝ) :
    fc hH φ - fc hH ψ = fc hH (fun t => φ t - ψ t) := by
  unfold fc
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  congr 3
  funext i
  push_cast
  ring

lemma fc_congr {H : Matrix n n ℂ} (hH : H.IsHermitian) (φ ψ : ℝ → ℝ)
    (h : ∀ i, φ (hH.eigenvalues i) = ψ (hH.eigenvalues i)) : fc hH φ = fc hH ψ := by
  unfold fc
  congr 3
  funext i
  rw [h i]

lemma fc_trace {H : Matrix n n ℂ} (hH : H.IsHermitian) (φ : ℝ → ℝ) :
    (fc hH φ).trace = ∑ i, ((φ (hH.eigenvalues i) : ℝ) : ℂ) := by
  have hU : star (hH.eigenvectorUnitary : Matrix n n ℂ) * (hH.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self _
  unfold fc
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]

lemma fc_smul {H : Matrix n n ℂ} (hH : H.IsHermitian) (c : ℝ) (φ : ℝ → ℝ) :
    (c : ℂ) • fc hH φ = fc hH (fun x => c * φ x) := by
  unfold fc
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  congr 3
  funext i
  simp

lemma fc_le_one {H : Matrix n n ℂ} (hH : H.IsHermitian) (φ : ℝ → ℝ)
    (hφ : ∀ i, φ (hH.eigenvalues i) ≤ 1) : (1 - fc hH φ).PosSemidef := by
  rw [← fc_one hH, fc_sub]
  exact fc_psd hH _ (fun i => by have := hφ i; linarith)


lemma trace_mul_psd {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  obtain ⟨r, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hB
  rw [hv, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have h1 : (A * vecMulVec (v i) (star (v i))).trace = star (v i) ⬝ᵥ (A *ᵥ v i) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h1]
  exact (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (v i))).1

/-- `Re Tr(K W) ≤ Re Tr K` for `K ⪰ 0` and `W ⪯ I`. -/
lemma trace_mul_le {n : Type} [Fintype n] [DecidableEq n] (K W : Matrix n n ℂ)
    (hK : K.PosSemidef) (hW1 : (1 - W).PosSemidef) : (K * W).trace.re ≤ K.trace.re := by
  have h := trace_mul_psd (1 - W) K hW1 hK
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, Matrix.trace_mul_comm W K] at h
  linarith


end FCK

namespace P6W
open T1W FCK

section Core
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

lemma ampliate_choi (R : Type) [Fintype R] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (X : Matrix (A × R) (A × R) ℂ) (p q : B × R) :
    ampliate R Φ X p q = ∑ r, ∑ r', X (r, p.2) (r', q.2) * choi Φ (p.1, r) (q.1, r') := by
  conv_lhs => rw [← choiInvP5_choi Φ]
  simp only [ampliate, Matrix.of_apply, choiInvP5_apply]

/-- the vector state built from `G` -/
noncomputable def vstate {R : Type} [Fintype R] (G : Matrix R A ℂ) : Matrix (A × R) (A × R) ℂ :=
  Matrix.vecMulVec (fun p : A × R => G p.2 p.1) (star (fun p : A × R => G p.2 p.1))

lemma ampliate_vstate (R : Type) [Fintype R] [DecidableEq R] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (G : Matrix R A ℂ) :
    ampliate R Φ (vstate G) = ((1 : Matrix B B ℂ) ⊗ₖ G) * choi Φ * ((1 : Matrix B B ℂ) ⊗ₖ G)ᴴ := by
  ext ⟨b, s⟩ ⟨b', s'⟩
  rw [ampliate_choi]
  simp only [vstate, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, star_ite',
    star_one, star_zero, mul_ite, mul_one, mul_zero, Finset.sum_mul, star_mul', Finset.sum_ite_eq']
  conv_rhs => rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have : ∀ x_1 : A, (∑ x_2 : B, ∑ x_3 : A, if b = x_2 then G s x_3 * choi Φ (x_2, x_3) (b', x_1) *
      star (G s' x_1) else 0) = ∑ x_3 : A, G s x_3 * choi Φ (b, x_3) (b', x_1) * star (G s' x_1) := by
    intro x_1
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
  ring

lemma vstate_psd {R : Type} [Fintype R] (G : Matrix R A ℂ) : (vstate G).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

lemma vstate_trace {R : Type} [Fintype R] (G : Matrix R A ℂ) :
    (vstate G).trace = (Gᴴ * G).trace := by
  simp only [vstate, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply,
    Fintype.sum_prod_type, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  ring

lemma trace_kron_one_mul (Z : Matrix (B × A) (B × A) ℂ) (W : Matrix A A ℂ) :
    (Z * ((1 : Matrix B B ℂ) ⊗ₖ W)).trace = (ptraceLeft Z * W).trace := by
  have e1 : (Z * ((1 : Matrix B B ℂ) ⊗ₖ W)).trace =
      ∑ b : B, ∑ a : A, ∑ a' : A, Z (b, a) (b, a') * W a' a := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_ite_eq']
    simp
  have e2 : (ptraceLeft Z * W).trace = ∑ a : A, ∑ a' : A, ∑ b : B, Z (b, a) (b, a') * W a' a := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ptraceLeft, Matrix.of_apply,
      Finset.sum_mul]
  rw [e1, e2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

lemma pairing (Z : Matrix (B × A) (B × A) ℂ) {R : Type} [Fintype R] [DecidableEq R]
    (G : Matrix R A ℂ) :
    (((1 : Matrix B B ℂ) ⊗ₖ G) * Z * ((1 : Matrix B B ℂ) ⊗ₖ G)ᴴ).trace =
      (ptraceLeft Z * (Gᴴ * G)).trace := by
  rw [Matrix.trace_mul_cycle, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_mul_comm, trace_kron_one_mul]

end Core


section PosPart
open scoped Matrix.Norms.L2Operator
variable {m : Type} [Fintype m] [DecidableEq m]

lemma pos_part_bound [Nonempty m] (Y : Matrix m m ℂ) (hY : Y.IsHermitian) (hT : Y.trace = 0) :
    ∃ Yp : Matrix m m ℂ, Yp.PosSemidef ∧ (Yp - Y).PosSemidef ∧
      Yp.trace.re ≤ WildeQIT.traceNorm Y / 2 := by
  refine ⟨fc hY (fun x => max x 0), fc_psd _ _ (fun i => le_max_right _ _), ?_, ?_⟩
  · have e := fc_sub hY (fun x => max x 0) (fun x => x)
    rw [fc_id] at e
    rw [e]
    exact fc_psd _ _ (fun i => sub_nonneg.mpr (le_max_left _ _))
  · set S := fc hY (fun x => if 0 ≤ x then 1 else -1) with hSdef
    have hSh : star S = S := by rw [Matrix.star_eq_conjTranspose]; exact fc_herm _ _
    have hSS : S * S = 1 := by
      rw [hSdef, fc_mul, ← fc_one hY]
      apply fc_congr; intro i; split_ifs <;> norm_num
    have hSu : S ∈ unitary (Matrix m m ℂ) := ⟨by rw [hSh, hSS], by rw [hSh, hSS]⟩
    have hn : ‖S‖ ≤ 1 := by rw [CStarRing.norm_of_mem_unitary hSu]
    have hp := HKOT23.LocalTraceNorm.trace_pairing_contraction Y S hn
    have hYS : Y * S = fc hY (fun x => |x|) := by
      conv_lhs => rw [← fc_id hY]
      rw [hSdef, fc_mul]
      apply fc_congr; intro i
      split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (not_le.mp h)]; ring
    rw [hYS, fc_trace] at hp
    have hT' := hT
    rw [← fc_id hY, fc_trace] at hT'
    rw [fc_trace]
    have h1 : ‖∑ i, ((|hY.eigenvalues i| : ℝ) : ℂ)‖ = ∑ i, |hY.eigenvalues i| := by
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]
    rw [h1] at hp
    have h2 : ∑ i, hY.eigenvalues i = 0 := by
      rw [← Complex.ofReal_sum] at hT'
      exact_mod_cast hT'
    have h3 : (∑ i, ((max (hY.eigenvalues i) 0 : ℝ) : ℂ)).re = ∑ i, max (hY.eigenvalues i) 0 := by
      rw [← Complex.ofReal_sum, Complex.ofReal_re]
    rw [h3]
    have h4 : ∀ x : ℝ, max x 0 = (|x| + x) / 2 := by
      intro x
      rcases le_total 0 x with h | h
      · rw [max_eq_left h, abs_of_nonneg h]; ring
      · rw [max_eq_right h, abs_of_nonpos h]; ring
    simp only [h4]
    rw [← Finset.sum_div, Finset.sum_add_distrib, h2, add_zero]
    linarith

end PosPart


section Decomp
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

lemma ptraceLeft_sub (X Y : Matrix (B × A) (B × A) ℂ) :
    ptraceLeft (X - Y) = ptraceLeft X - ptraceLeft Y := by
  ext a a'; simp [ptraceLeft, Finset.sum_sub_distrib]

lemma ptraceLeft_eq_sum (Z : Matrix (B × A) (B × A) ℂ) :
    ptraceLeft Z = ∑ b : B, (Matrix.of fun (p : B × A) (a : A) => if p = (b, a) then (1 : ℂ) else 0)ᴴ *
      Z * (Matrix.of fun (p : B × A) (a : A) => if p = (b, a) then (1 : ℂ) else 0) := by
  ext a a'
  rw [Matrix.sum_apply]
  simp only [ptraceLeft, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_ite',
    star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma ptraceLeft_psd (Z : Matrix (B × A) (B × A) ℂ) (hZ : Z.PosSemidef) :
    (ptraceLeft Z).PosSemidef := by
  rw [ptraceLeft_eq_sum]
  exact Matrix.posSemidef_sum _ fun b _ => hZ.conjTranspose_mul_mul_same _

lemma choi_sub (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : choi (Φ - Ψ) = choi Φ - choi Ψ := by
  ext p q; simp [choi]

lemma elem_le (Λ N : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΛ : IsChannel Λ) (hN : IsChannel N)
    (k : ℕ) (ρ : Matrix (A × Fin k) (A × Fin k) ℂ) (hρ : IsState ρ) :
    WildeQIT.traceNorm (ampliate (Fin k) (Λ - N) ρ) ≤ 2 := by
  rw [ampliate_sub]
  have h1 := hΛ.1 k ρ hρ.1
  have h2 := hN.1 k ρ hρ.1
  have tri := HKOT23.LocalTraceNorm.hermitian_traceNorm_triangle _ _ h1.1 h2.1.neg
  rw [← sub_eq_add_neg, tn_neg, tn_psd _ h1, tn_psd _ h2, trace_ampliate _ _ hΛ.2,
    trace_ampliate _ _ hN.2, hρ.2] at tri
  simp only [Complex.one_re] at tri
  linarith

lemma diamond_ge (Λ N : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΛ : IsChannel Λ) (hN : IsChannel N)
    (k : ℕ) (ρ : Matrix (A × Fin k) (A × Fin k) ℂ) (hρ : IsState ρ) :
    WildeQIT.traceNorm (ampliate (Fin k) (Λ - N) ρ) ≤ diamondNorm (Λ - N) := by
  unfold diamondNorm
  apply le_csSup
  · refine ⟨2, ?_⟩
    rintro t ⟨k', ρ', hρ', rfl⟩
    exact elem_le Λ N hΛ hN k' ρ' hρ'
  · exact ⟨k, ρ, hρ, rfl⟩

end Decomp


section ExistsZ
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty A]

lemma exists_Z_posdef (Λ Ξ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΛ : IsChannel Λ) (hΞ : IsChannel Ξ)
    (ρ : Matrix A A ℂ) (hρ : ρ.PosDef) (hρ1 : ρ.trace = 1) :
    ∃ Z : Matrix (B × A) (B × A) ℂ, Z.PosSemidef ∧ (Z - (choi Λ - choi Ξ)).PosSemidef ∧
      (ptraceLeft Z * ρ).trace.re ≤ diamondNorm (Λ - Ξ) / 2 := by
  haveI : Nonempty B := nonempty_of_channel' Λ hΛ
  set C := choi Λ - choi Ξ with hCdef
  have hCh : Cᴴ = C := by
    rw [hCdef, Matrix.conjTranspose_sub, (choi_psd_of_CP Λ hΛ.1).1.eq, (choi_psd_of_CP Ξ hΞ.1).1.eq]
  have hC0 : ptraceLeft C = 0 := by
    rw [hCdef, ptraceLeft_sub, ptrace_of_isTP Λ hΛ.2, ptrace_of_isTP Ξ hΞ.2, sub_self]
  have hρh : ρ.IsHermitian := hρ.1
  have hpos : ∀ i, 0 < hρh.eigenvalues i := hρ.eigenvalues_pos
  set G := fc hρh (fun x => Real.sqrt x) with hGdef
  set Gi := fc hρh (fun x => 1 / Real.sqrt x) with hGidef
  have hGh : Gᴴ = G := fc_herm _ _
  have hGG : G * G = ρ := by
    rw [hGdef, fc_mul]
    conv_rhs => rw [← fc_id hρh]
    apply fc_congr; intro i
    exact Real.mul_self_sqrt (hpos i).le
  have hGiG : Gi * G = 1 := by
    rw [hGdef, hGidef, fc_mul, ← fc_one hρh]
    apply fc_congr; intro i
    have := Real.sqrt_pos.mpr (hpos i)
    field_simp
  have hGGi : G * Gi = 1 := by
    rw [hGdef, hGidef, fc_mul, ← fc_one hρh]
    apply fc_congr; intro i
    have := Real.sqrt_pos.mpr (hpos i)
    field_simp
  set k := Fintype.card A with hk
  let e : A ≃ Fin k := Fintype.equivFin A
  obtain ⟨G', hG'⟩ : ∃ G' : Matrix (Fin k) A ℂ, ∀ s r, G' s r = G (e.symm s) r :=
    ⟨Matrix.of fun s r => G (e.symm s) r, fun _ _ => rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Matrix A (Fin k) ℂ, ∀ r s, H r s = Gi r (e.symm s) :=
    ⟨Matrix.of fun r s => Gi r (e.symm s), fun _ _ => rfl⟩
  have hHG : H * G' = 1 := by
    ext r r'
    simp only [Matrix.mul_apply, hH, hG']
    rw [show (∑ s : Fin k, Gi r (e.symm s) * G (e.symm s) r') = ∑ u : A, Gi r u * G u r' from
      Fintype.sum_equiv e.symm _ _ (fun s => rfl)]
    rw [← Matrix.mul_apply, hGiG]
  have hGH : G' * H = 1 := by
    ext s s'
    simp only [Matrix.mul_apply, hH, hG']
    rw [← Matrix.mul_apply, hGGi, Matrix.one_apply, Matrix.one_apply]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  have hG'G' : G'ᴴ * G' = ρ := by
    ext r r'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hG']
    rw [show (∑ s : Fin k, star (G (e.symm s) r) * G (e.symm s) r') =
        ∑ u : A, star (G u r) * G u r' from Fintype.sum_equiv e.symm _ _ (fun s => rfl)]
    rw [show ρ = Gᴴ * G by rw [hGh, hGG]]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  set Y := ((1 : Matrix B B ℂ) ⊗ₖ G') * C * ((1 : Matrix B B ℂ) ⊗ₖ G')ᴴ with hYdef
  have hYh : Y.IsHermitian := by
    rw [Matrix.IsHermitian, hYdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hCh, Matrix.mul_assoc]
  have hYtr : Y.trace = 0 := by
    rw [hYdef, pairing, hC0, Matrix.zero_mul, Matrix.trace_zero]
  obtain ⟨Yp, hYp, hYpY, hYpb⟩ := pos_part_bound Y hYh hYtr
  -- Y is the output of Λ - Ξ on a vector state
  have hstate : IsState (vstate G') := by
    refine ⟨vstate_psd G', ?_⟩
    rw [vstate_trace, hG'G', hρ1]
  have hYamp : ampliate (Fin k) (Λ - Ξ) (vstate G') = Y := by
    rw [ampliate_vstate, choi_sub]
  have hdia := diamond_ge Λ Ξ hΛ hΞ k (vstate G') hstate
  rw [hYamp] at hdia
  set Z := ((1 : Matrix B B ℂ) ⊗ₖ H) * Yp * ((1 : Matrix B B ℂ) ⊗ₖ H)ᴴ with hZdef
  have hconj : ((1 : Matrix B B ℂ) ⊗ₖ H) * Y * ((1 : Matrix B B ℂ) ⊗ₖ H)ᴴ = C := by
    rw [hYdef, show (1 : Matrix B B ℂ) ⊗ₖ H * ((1 : Matrix B B ℂ) ⊗ₖ G' * C *
      ((1 : Matrix B B ℂ) ⊗ₖ G')ᴴ) * ((1 : Matrix B B ℂ) ⊗ₖ H)ᴴ =
      ((1 : Matrix B B ℂ) ⊗ₖ H * (1 : Matrix B B ℂ) ⊗ₖ G') * C *
      ((1 : Matrix B B ℂ) ⊗ₖ H * (1 : Matrix B B ℂ) ⊗ₖ G')ᴴ by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hHG, Matrix.one_kronecker_one,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  refine ⟨Z, hYp.mul_mul_conjTranspose_same _, ?_, ?_⟩
  · have e : Z - C = ((1 : Matrix B B ℂ) ⊗ₖ H) * (Yp - Y) * ((1 : Matrix B B ℂ) ⊗ₖ H)ᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hconj]
    rw [e]; exact hYpY.mul_mul_conjTranspose_same _
  · have e : (ptraceLeft Z * ρ).trace = Yp.trace := by
      rw [← hG'G', ← pairing, hZdef]
      rw [show (1 : Matrix B B ℂ) ⊗ₖ G' * ((1 : Matrix B B ℂ) ⊗ₖ H * Yp *
        ((1 : Matrix B B ℂ) ⊗ₖ H)ᴴ) * ((1 : Matrix B B ℂ) ⊗ₖ G')ᴴ =
        ((1 : Matrix B B ℂ) ⊗ₖ G' * (1 : Matrix B B ℂ) ⊗ₖ H) * Yp *
        ((1 : Matrix B B ℂ) ⊗ₖ G' * (1 : Matrix B B ℂ) ⊗ₖ H)ᴴ by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]]
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hGH, Matrix.one_kronecker_one,
        Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rw [e]
    linarith

end ExistsZ


section Approx
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty A]

lemma exists_Z (Λ Ξ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΛ : IsChannel Λ) (hΞ : IsChannel Ξ)
    (ρ : Matrix A A ℂ) (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ Z : Matrix (B × A) (B × A) ℂ, Z.PosSemidef ∧ (Z - (choi Λ - choi Ξ)).PosSemidef ∧
      (1 - δ) * (ptraceLeft Z * ρ).trace.re ≤ diamondNorm (Λ - Ξ) / 2 := by
  have hk : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  set ρd := (((1 - δ : ℝ)) : ℂ) • ρ + (((δ / Fintype.card A : ℝ)) : ℂ) • (1 : Matrix A A ℂ) with hρd
  have hρdpos : ρd.PosDef := by
    have h1 : ((((1 - δ : ℝ)) : ℂ) • ρ).PosSemidef := hρ.smul (by exact_mod_cast (by linarith : (0:ℝ) ≤ 1 - δ))
    have h2 : ((((δ / Fintype.card A : ℝ)) : ℂ) • (1 : Matrix A A ℂ)).PosDef :=
      Matrix.PosDef.one.smul (by exact_mod_cast (by positivity : (0:ℝ) < δ / Fintype.card A))
    exact Matrix.PosDef.posSemidef_add h1 h2
  have hρd1 : ρd.trace = 1 := by
    rw [hρd, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hρ1, Matrix.trace_one]
    simp only [smul_eq_mul, mul_one]
    push_cast
    field_simp
    ring
  obtain ⟨Z, hZ, hZC, hb⟩ := exists_Z_posdef Λ Ξ hΛ hΞ ρd hρdpos hρd1
  refine ⟨Z, hZ, hZC, ?_⟩
  have hpZ := ptraceLeft_psd Z hZ
  have e : (ptraceLeft Z * ρd).trace.re = (1 - δ) * (ptraceLeft Z * ρ).trace.re +
      (δ / Fintype.card A) * (ptraceLeft Z).trace.re := by
    rw [hρd, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul]
    simp only [smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
  have h0 : 0 ≤ (ptraceLeft Z).trace.re := (Complex.nonneg_iff.mp hpZ.trace_nonneg).1
  have h00 : 0 ≤ (δ / Fintype.card A) * (ptraceLeft Z).trace.re := by positivity
  linarith

end Approx

section Compact
variable {A : Type} [Fintype A] [DecidableEq A]

lemma isCompact_states : IsCompact {ρ : Matrix A A ℂ | ρ.PosSemidef ∧ ρ.trace = 1} := by
  set S1 := {B : Matrix A A ℂ | (Bᴴ * B).trace = 1} with hS1
  have hcont : Continuous (fun B : Matrix A A ℂ => (Bᴴ * B).trace) := by fun_prop
  have hclosed : IsClosed S1 := isClosed_eq hcont continuous_const
  have hK : IsCompact (Set.pi Set.univ (fun _ : A => Set.pi Set.univ
      (fun _ : A => Metric.closedBall (0 : ℂ) 1)) : Set (A → A → ℂ)) :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_closedBall 0 1))
  have hsub : S1 ⊆ (Set.pi Set.univ (fun _ : A => Set.pi Set.univ
      (fun _ : A => Metric.closedBall (0 : ℂ) 1)) : Set (A → A → ℂ)) := by
    intro B hB i _ j _
    simp only [Metric.mem_closedBall, dist_zero_right]
    have h1 : (Bᴴ * B).trace = ∑ k, ∑ l, ((‖B l k‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    rw [hB] at h1
    have h2 : (1 : ℝ) = ∑ k, ∑ l, ‖B l k‖ ^ 2 := by
      have := congrArg Complex.re h1
      simp only [Complex.one_re] at this
      rw [this, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun l _ => Complex.ofReal_re _
    have h3 : ‖B i j‖ ^ 2 ≤ 1 := by
      rw [h2]
      calc ‖B i j‖ ^ 2 ≤ ∑ l, ‖B l j‖ ^ 2 :=
            Finset.single_le_sum (f := fun l => ‖B l j‖ ^ 2) (fun l _ => by positivity)
              (Finset.mem_univ i)
        _ ≤ ∑ k, ∑ l, ‖B l k‖ ^ 2 :=
            Finset.single_le_sum (f := fun k => ∑ l, ‖B l k‖ ^ 2)
              (fun k _ => Finset.sum_nonneg fun l _ => by positivity) (Finset.mem_univ j)
    nlinarith [norm_nonneg (B i j)]
  have hS1c : IsCompact S1 := hK.of_isClosed_subset hclosed hsub
  have himg : {ρ : Matrix A A ℂ | ρ.PosSemidef ∧ ρ.trace = 1} = (fun B => Bᴴ * B) '' S1 := by
    ext ρ
    constructor
    · rintro ⟨hρ, hρ1⟩
      refine ⟨fc hρ.1 (fun x => Real.sqrt x), ?_, ?_⟩
      · have e : (fc hρ.1 (fun x => Real.sqrt x))ᴴ * fc hρ.1 (fun x => Real.sqrt x) = ρ := by
          rw [fc_herm, fc_mul]
          conv_rhs => rw [← fc_id hρ.1]
          apply fc_congr; intro i
          exact Real.mul_self_sqrt (hρ.eigenvalues_nonneg i)
        show (_ : Matrix A A ℂ).trace = 1
        rw [e, hρ1]
      · show (fc hρ.1 (fun x => Real.sqrt x))ᴴ * fc hρ.1 (fun x => Real.sqrt x) = ρ
        rw [fc_herm, fc_mul]
        conv_rhs => rw [← fc_id hρ.1]
        apply fc_congr; intro i
        exact Real.mul_self_sqrt (hρ.eigenvalues_nonneg i)
    · rintro ⟨B, hB, rfl⟩
      exact ⟨Matrix.posSemidef_conjTranspose_mul_self B, hB⟩
  rw [himg]
  exact hS1c.image (by fun_prop)

end Compact


section SionStep
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty A]

lemma real_smul_mat {m n : Type} (a : ℝ) (M : Matrix m n ℂ) : a • M = (a : ℂ) • M := by
  ext i j; simp [Complex.real_smul]

lemma convex_states : Convex ℝ {ρ : Matrix A A ℂ | ρ.PosSemidef ∧ ρ.trace = 1} := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · rw [real_smul_mat, real_smul_mat]
    exact (hx.1.smul (by exact_mod_cast ha)).add (hy.1.smul (by exact_mod_cast hb))
  · rw [Matrix.trace_add, real_smul_mat, real_smul_mat, Matrix.trace_smul, Matrix.trace_smul,
      hx.2, hy.2]
    simp only [smul_eq_mul, mul_one]
    exact_mod_cast hab

lemma convex_dom (C : Matrix (B × A) (B × A) ℂ) :
    Convex ℝ {Z : Matrix (B × A) (B × A) ℂ | Z.PosSemidef ∧ (Z - C).PosSemidef} := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · rw [real_smul_mat, real_smul_mat]
    exact (hx.1.smul (by exact_mod_cast ha)).add (hy.1.smul (by exact_mod_cast hb))
  · have e : a • x + b • y - C = (a : ℂ) • (x - C) + (b : ℂ) • (y - C) := by
      rw [real_smul_mat, real_smul_mat, smul_sub, smul_sub]
      have : C = ((a : ℂ) + (b : ℂ)) • C := by
        rw [show (a : ℂ) + (b : ℂ) = ((a + b : ℝ) : ℂ) by push_cast; ring, hab]; simp
      conv_lhs => rw [this, add_smul]
      abel
    rw [e]
    exact (hx.2.smul (by exact_mod_cast ha)).add (hy.2.smul (by exact_mod_cast hb))

lemma trace_mul_states_nonneg (W ρ : Matrix A A ℂ) (hW : W.PosSemidef) (hρ : ρ.PosSemidef) :
    0 ≤ (W * ρ).trace.re := trace_mul_psd W ρ hW hρ

lemma exists_dom (Λ Ξ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΛ : IsChannel Λ) (hΞ : IsChannel Ξ)
    (t : ℝ) (ht : diamondNorm (Λ - Ξ) / 2 < t) :
    ∃ Z : Matrix (B × A) (B × A) ℂ, Z.PosSemidef ∧ (Z - (choi Λ - choi Ξ)).PosSemidef ∧
      ∀ ρ : Matrix A A ℂ, ρ.PosSemidef → ρ.trace = 1 → (ptraceLeft Z * ρ).trace.re < t := by
  set C := choi Λ - choi Ξ with hCdef
  set ε := diamondNorm (Λ - Ξ) with hεdef
  have hε0 : 0 ≤ ε := diamond_nonneg _
  set X := {ρ : Matrix A A ℂ | ρ.PosSemidef ∧ ρ.trace = 1} with hXdef
  set Y := {Z : Matrix (B × A) (B × A) ℂ | Z.PosSemidef ∧ (Z - C).PosSemidef} with hYdef
  set f : Matrix A A ℂ → Matrix (B × A) (B × A) ℂ → ℝ :=
    fun ρ Z => -(ptraceLeft Z * ρ).trace.re with hfdef
  have hk : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  set ρ0 : Matrix A A ℂ := (((1 / Fintype.card A : ℝ)) : ℂ) • (1 : Matrix A A ℂ) with hρ0def
  have hρ0 : ρ0 ∈ X := by
    refine ⟨Matrix.PosSemidef.one.smul (by exact_mod_cast (by positivity : (0:ℝ) ≤ 1 / Fintype.card A)), ?_⟩
    rw [hρ0def, Matrix.trace_smul, Matrix.trace_one]
    simp only [smul_eq_mul]
    push_cast
    field_simp
  have hZ0 : choi Λ ∈ Y := by
    refine ⟨choi_psd_of_CP Λ hΛ.1, ?_⟩
    rw [hCdef, sub_sub_cancel]; exact choi_psd_of_CP Ξ hΞ.1
  have hXc : IsCompact X := isCompact_states
  -- the two forms of the pairing
  have hform : ∀ ρ Z, f ρ Z = -(Z * ((1 : Matrix B B ℂ) ⊗ₖ ρ)).trace.re := by
    intro ρ Z; simp only [hfdef, trace_kron_one_mul]
  have hcont1 : ∀ Z, Continuous (fun ρ => f ρ Z) := by
    intro Z; simp only [hfdef]; fun_prop
  have hcont2 : ∀ ρ, Continuous (fun Z => f ρ Z) := by
    intro ρ; simp only [hform]; fun_prop
  have hle0 : ∀ ρ ∈ X, ∀ Z ∈ Y, f ρ Z ≤ 0 := by
    intro ρ hρ Z hZ
    have := trace_mul_states_nonneg (ptraceLeft Z) ρ (ptraceLeft_psd Z hZ.1) hρ.1
    simp only [hfdef]; linarith
  -- lower bounds from compactness
  have hbdd : ∀ Z, ∃ m : ℝ, ∀ ρ ∈ X, m ≤ f ρ Z := by
    intro Z
    obtain ⟨m, hm⟩ := hXc.bddBelow_image (hcont1 Z).continuousOn
    exact ⟨m, fun ρ hρ => hm ⟨ρ, hρ, rfl⟩⟩
  -- convexity in each variable
  have hqcvx : ∀ Z ∈ Y, QuasiconvexOn ℝ X (fun ρ => f ρ Z) := by
    intro Z _
    refine (ConvexOn.quasiconvexOn ⟨convex_states, fun x _ y _ a b _ _ _ => le_of_eq ?_⟩)
    simp only [hfdef, smul_eq_mul]
    rw [real_smul_mat, real_smul_mat, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul]
    simp only [smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
    ring
  have hqccv : ∀ ρ ∈ X, QuasiconcaveOn ℝ Y (fun Z => f ρ Z) := by
    intro ρ _
    refine (ConcaveOn.quasiconcaveOn ⟨convex_dom C, fun x _ y _ a b _ _ _ => le_of_eq ?_⟩)
    simp only [hform, smul_eq_mul]
    rw [real_smul_mat, real_smul_mat, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul]
    simp only [smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
    ring
  -- the four extremal values
  set sup_y : Matrix A A ℂ → ℝ := fun ρ => sSup {b | ∃ Z ∈ Y, f ρ Z = b} with hsupy
  have h_sup_y : ∀ ρ ∈ X, IsLUB {b | ∃ Z ∈ Y, f ρ Z = b} (sup_y ρ) := by
    intro ρ hρ
    have hne : ({b | ∃ Z ∈ Y, f ρ Z = b} : Set ℝ).Nonempty := ⟨f ρ (choi Λ), choi Λ, hZ0, rfl⟩
    have hbd : BddAbove ({b | ∃ Z ∈ Y, f ρ Z = b} : Set ℝ) := by
      refine ⟨0, ?_⟩
      rintro b ⟨Z, hZ, rfl⟩
      exact hle0 ρ hρ Z hZ
    exact isLUB_csSup hne hbd
  set inf_sup : ℝ := sInf {b | ∃ ρ ∈ X, sup_y ρ = b} with hinfsup
  have h_inf_sup : IsGLB {b | ∃ ρ ∈ X, sup_y ρ = b} inf_sup := by
    have hne : ({b | ∃ ρ ∈ X, sup_y ρ = b} : Set ℝ).Nonempty := ⟨sup_y ρ0, ρ0, hρ0, rfl⟩
    have hbd : BddBelow ({b | ∃ ρ ∈ X, sup_y ρ = b} : Set ℝ) := by
      obtain ⟨m, hm⟩ := hbdd (choi Λ)
      refine ⟨m, ?_⟩
      rintro b ⟨ρ, hρ, rfl⟩
      exact (hm ρ hρ).trans ((h_sup_y ρ hρ).1 ⟨choi Λ, hZ0, rfl⟩)
    exact isGLB_csInf hne hbd
  set inf_x : Matrix (B × A) (B × A) ℂ → ℝ := fun Z => sInf {b | ∃ ρ ∈ X, f ρ Z = b} with hinfx
  have h_inf_x : ∀ Z ∈ Y, IsGLB {b | ∃ ρ ∈ X, f ρ Z = b} (inf_x Z) := by
    intro Z _
    have hne : ({b | ∃ ρ ∈ X, f ρ Z = b} : Set ℝ).Nonempty := ⟨f ρ0 Z, ρ0, hρ0, rfl⟩
    have hbd : BddBelow ({b | ∃ ρ ∈ X, f ρ Z = b} : Set ℝ) := by
      obtain ⟨m, hm⟩ := hbdd Z
      refine ⟨m, ?_⟩
      rintro b ⟨ρ, hρ, rfl⟩
      exact hm ρ hρ
    exact isGLB_csInf hne hbd
  set sup_inf : ℝ := sSup {b | ∃ Z ∈ Y, inf_x Z = b} with hsupinf
  have h_sup_inf : IsLUB {b | ∃ Z ∈ Y, inf_x Z = b} sup_inf := by
    have hne : ({b | ∃ Z ∈ Y, inf_x Z = b} : Set ℝ).Nonempty := ⟨inf_x (choi Λ), choi Λ, hZ0, rfl⟩
    have hbd : BddAbove ({b | ∃ Z ∈ Y, inf_x Z = b} : Set ℝ) := by
      refine ⟨0, ?_⟩
      rintro b ⟨Z, hZ, rfl⟩
      exact ((h_inf_x Z hZ).1 ⟨ρ0, hρ0, rfl⟩).trans (hle0 ρ0 hρ0 Z hZ)
    exact isLUB_csSup hne hbd
  have hsion := FamousTheorems.sion_minimax_theorem (X := X) (Y := Y) (f := f) ⟨ρ0, hρ0⟩ hXc
    convex_states (convex_dom C)
    (fun Z _ => (hcont1 Z).lowerSemicontinuous.lowerSemicontinuousOn _) hqcvx
    (fun ρ _ => (hcont2 ρ).upperSemicontinuous.upperSemicontinuousOn _) hqccv
    sup_y h_sup_y inf_sup h_inf_sup inf_x h_inf_x sup_inf h_sup_inf
  -- the value is at least -ε/(2(1-δ)) > -t
  have ht0 : 0 < t := by linarith
  set q := ε / (2 * t) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one (by positivity)]; linarith
  set δ := (1 - q) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδ1 : δ < 1 := by rw [hδ]; linarith
  have hkey : -t < -(ε / 2) / (1 - δ) := by
    have h1 : 0 < 1 - δ := by linarith
    rw [neg_div, neg_lt_neg_iff, div_lt_iff₀ h1]
    have : ε = 2 * t * q := by rw [hq]; field_simp
    rw [this, hδ]; nlinarith
  have hlow : -(ε / 2) / (1 - δ) ≤ inf_sup := by
    apply h_inf_sup.2
    rintro b ⟨ρ, hρ, rfl⟩
    obtain ⟨Z, hZ, hZC, hb⟩ := exists_Z Λ Ξ hΛ hΞ ρ hρ.1 hρ.2 δ hδ0 hδ1
    have h1 : -(ε / 2) / (1 - δ) ≤ f ρ Z := by
      simp only [hfdef]
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by linarith)]
      linarith
    exact h1.trans ((h_sup_y ρ hρ).1 ⟨Z, ⟨hZ, hZC⟩, rfl⟩)
  rw [hsion] at hlow
  have hlt : -t < sup_inf := lt_of_lt_of_le hkey hlow
  obtain ⟨b, ⟨Z, hZ, rfl⟩, hb⟩ := exists_lt_of_lt_csSup
    (⟨inf_x (choi Λ), choi Λ, hZ0, rfl⟩ : ({b | ∃ Z ∈ Y, inf_x Z = b} : Set ℝ).Nonempty) hlt
  refine ⟨Z, hZ.1, hZ.2, fun ρ hρ hρ1 => ?_⟩
  have h1 := (h_inf_x Z hZ).1 ⟨ρ, ⟨hρ, hρ1⟩, rfl⟩
  simp only [hfdef] at h1
  linarith

end SionStep


section DecompLemma
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty A]

lemma trace_mul_vmv {m : Type} [Fintype m] (W : Matrix m m ℂ) (u : m → ℂ) :
    (W * Matrix.vecMulVec u (star u)).trace = star u ⬝ᵥ (W *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma ptraceLeft_add (X Y : Matrix (B × A) (B × A) ℂ) :
    ptraceLeft (X + Y) = ptraceLeft X + ptraceLeft Y := by
  ext a a'; simp [ptraceLeft, Finset.sum_add_distrib]

lemma ptraceLeft_smul (c : ℂ) (X : Matrix (B × A) (B × A) ℂ) :
    ptraceLeft (c • X) = c • ptraceLeft X := by
  ext a a'; simp [ptraceLeft, Finset.mul_sum]

lemma choi_smul (c : ℂ) (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : choi (c • Φ) = c • choi Φ := by
  ext p q; simp [choi]

lemma decomp (Λ Ξ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΛ : IsChannel Λ) (hΞ : IsChannel Ξ)
    (t : ℝ) (ht : diamondNorm (Λ - Ξ) / 2 < t) :
    ∃ P Q : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ, IsChannel P ∧ IsChannel Q ∧
      Λ - Ξ = (t : ℂ) • (P - Q) := by
  haveI : Nonempty B := nonempty_of_channel' Λ hΛ
  obtain ⟨b0⟩ := (inferInstance : Nonempty B)
  obtain ⟨Z, hZ, hZC, hρ⟩ := exists_dom Λ Ξ hΛ hΞ t ht
  have ht0 : 0 < t := by have := diamond_nonneg (Λ - Ξ); linarith
  set C := choi Λ - choi Ξ with hCdef
  have hC0 : ptraceLeft C = 0 := by
    rw [hCdef, ptraceLeft_sub, ptrace_of_isTP Λ hΛ.2, ptrace_of_isTP Ξ hΞ.2, sub_self]
  set W := ptraceLeft Z with hWdef
  have hWpsd : W.PosSemidef := ptraceLeft_psd Z hZ
  have hWh : W.IsHermitian := hWpsd.1
  -- the eigenvalues of `W` are below `t`
  have heig : ∀ i, hWh.eigenvalues i < t := by
    intro i
    set u := (hWh.eigenvectorBasis i).ofLp with hu
    have hu1 : star u ⬝ᵥ u = 1 := by
      have := (hWh.eigenvectorBasis.orthonormal.1 i)
      rw [EuclideanSpace.norm_eq] at this
      have h2 : ∑ j, ‖u j‖ ^ 2 = 1 := by
        have h3 := congrArg (· ^ 2) this
        simp only [one_pow] at h3
        rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ => by positivity)] at h3
        exact h3
      simp only [dotProduct, Pi.star_apply]
      have : ∀ j, star (u j) * u j = ((‖u j‖ ^ 2 : ℝ) : ℂ) := by
        intro j; rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      simp only [this]
      rw [← Complex.ofReal_sum, h2]; simp
    have hst : (Matrix.vecMulVec u (star u)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star u
    have htr : (Matrix.vecMulVec u (star u)).trace = 1 := by
      rw [← hu1]
      simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have h1 := hρ _ hst htr
    rw [trace_mul_vmv] at h1
    have h3 : hWh.eigenvalues i = (star u ⬝ᵥ (W *ᵥ u)).re := hWh.eigenvalues_eq i
    linarith
  -- the completion `M = t - W`
  set M := (t : ℂ) • (1 : Matrix A A ℂ) - W with hMdef
  have hM : M.PosSemidef := by
    have e : M = fc hWh (fun x => t - x) := by
      rw [hMdef, ← fc_sub hWh (fun _ => t) (fun x => x), fc_id]
      congr 1
      have := fc_smul hWh t (fun _ => 1)
      rw [fc_one] at this
      rw [this]
      apply fc_congr; intro i; simp
    rw [e]
    exact fc_psd _ _ (fun i => sub_nonneg.mpr (heig i).le)
  set σ : Matrix B B ℂ := Matrix.diagonal (fun b => if b = b0 then 1 else 0) with hσdef
  have hσ : σ.PosSemidef := Matrix.PosSemidef.diagonal (fun b => by
    by_cases h : b = b0 <;> simp [h])
  have hσtr : σ.trace = 1 := by simp [hσdef, Matrix.trace_diagonal]
  set K := σ ⊗ₖ M with hKdef
  have hK : K.PosSemidef := hσ.kronecker hM
  have hKtr : ptraceLeft K = M := by
    ext a a'
    simp only [hKdef, ptraceLeft, Matrix.of_apply, Matrix.kroneckerMap_apply]
    rw [← Finset.sum_mul]
    have : ∑ b, σ b b = 1 := hσtr
    rw [this, one_mul]
  set CP := ((t : ℂ)⁻¹) • (Z + K) with hCPdef
  set CQ := ((t : ℂ)⁻¹) • (Z - C + K) with hCQdef
  have htc : (0 : ℂ) ≤ ((t : ℂ))⁻¹ := by
    have : (0 : ℝ) ≤ t⁻¹ := inv_nonneg.mpr ht0.le
    exact_mod_cast this
  have htne : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have hpt : ∀ X : Matrix (B × A) (B × A) ℂ, ptraceLeft X = W - ptraceLeft (Z - X) := by
    intro X; rw [ptraceLeft_sub, hWdef]; abel
  refine ⟨choiInvP5 CP, choiInvP5 CQ, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [isCP_iff, choi_choiInvP5]; exact (hZ.add hK).smul htc
  · apply isTP_of_ptrace
    rw [choi_choiInvP5, hCPdef, ptraceLeft_smul, ptraceLeft_add, hKtr, ← hWdef, hMdef]
    rw [add_sub_cancel, smul_smul, inv_mul_cancel₀ htne, one_smul]
  · rw [isCP_iff, choi_choiInvP5]; exact (hZC.add hK).smul htc
  · apply isTP_of_ptrace
    rw [choi_choiInvP5, hCQdef, ptraceLeft_smul, ptraceLeft_add, ptraceLeft_sub, hC0, hKtr,
      ← hWdef, hMdef, sub_zero]
    rw [add_sub_cancel, smul_smul, inv_mul_cancel₀ htne, one_smul]
  · apply choi_inj
    rw [choi_smul, choi_sub, choi_sub, choi_choiInvP5, choi_choiInvP5, hCPdef, hCQdef, ← smul_sub,
      smul_smul, mul_inv_cancel₀ htne, one_smul]
    rw [hCdef]
    abel

end DecompLemma


section Assembly
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
variable {n : ℕ} {B : Fin n → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]

/-- the feasible set of the RoI -/
def feas (Λ : (i : Fin n) → (Matrix A A ℂ →ₗ[ℂ] Matrix (B i) (B i) ℂ)) : Set ℝ :=
  {r : ℝ | 0 ≤ r ∧ ∃ N : (i : Fin n) → (Matrix A A ℂ →ₗ[ℂ] Matrix (B i) (B i) ℂ),
    (∀ i, IsChannel (N i)) ∧
      Compatible (fun i => ((1 + (r : ℂ))⁻¹) • (Λ i + (r : ℂ) • N i))}

lemma roi_eq (Λ : (i : Fin n) → (Matrix A A ℂ →ₗ[ℂ] Matrix (B i) (B i) ℂ)) :
    RoI Λ = sInf (feas Λ) := rfl

lemma feas_nonempty (Λ : (i : Fin n) → (Matrix A A ℂ →ₗ[ℂ] Matrix (B i) (B i) ℂ))
    (hΛ : ∀ i, IsChannel (Λ i)) : (feas Λ).Nonempty := by
  have hne : ∀ j, Nonempty (B j) := fun j => nonempty_of_channel' (Λ j) (hΛ j)
  let b0 : (j : Fin n) → B j := fun j => Classical.choice (hne j)
  refine ⟨n, by positivity, fun i => repl (b0 i), fun i => isChannel_repl _, Theta0 b0 Λ,
    isChannel_Theta0 b0 Λ hΛ, fun l => ?_⟩
  rw [marginal_Theta0 b0 Λ hΛ l]

lemma trace_conjW (b0 : (j : Fin n) → B j) (j : Fin n) (M : Matrix (B j) (B j) ℂ) :
    (conjMap (Wemb b0 j) M).trace = M.trace := by
  rw [conjMap_apply, Matrix.trace_mul_cycle, Wemb_isometry, Matrix.one_mul]

set_option maxHeartbeats 2000000 in
lemma step (Λ Ξ : (i : Fin n) → (Matrix A A ℂ →ₗ[ℂ] Matrix (B i) (B i) ℂ))
    (hΛ : ∀ i, IsChannel (Λ i)) (hΞ : ∀ i, IsChannel (Ξ i)) (r : ℝ) (hr : r ∈ feas Ξ)
    (t : Fin n → ℝ) (ht : ∀ i, diamondNorm (Λ i - Ξ i) / 2 < t i) :
    r + ∑ i, t i ∈ feas Λ := by
  obtain ⟨hr0, M, hM, J, hJ, hJm⟩ := hr
  have hdec : ∀ i, ∃ P Q : Matrix A A ℂ →ₗ[ℂ] Matrix (B i) (B i) ℂ, IsChannel P ∧ IsChannel Q ∧
      Λ i - Ξ i = (t i : ℂ) • (P - Q) := fun i => decomp (Λ i) (Ξ i) (hΛ i) (hΞ i) (t i) (ht i)
  choose P Q hP hQ hPQ using hdec
  have ht0 : ∀ i, 0 < t i := fun i => by have := diamond_nonneg (Λ i - Ξ i); linarith [ht i]
  have hne : ∀ j, Nonempty (B j) := fun j => nonempty_of_channel' (Λ j) (hΛ j)
  let b0 : (j : Fin n) → B j := fun j => Classical.choice (hne j)
  set s := r + ∑ i, t i with hsdef
  have hs0 : 0 ≤ s := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => (ht0 i).le); linarith
  set T : Fin n → ℝ := fun i => ∑ j ∈ Finset.univ.erase i, t j with hTdef
  have hT0 : ∀ i, 0 ≤ T i := fun i => Finset.sum_nonneg fun j _ => (ht0 j).le
  have hsT : ∀ i, t i + T i = ∑ j, t j := fun i => Finset.add_sum_erase _ _ (Finset.mem_univ i)
  have hspos : ∀ i : Fin n, 0 < s := fun i => by
    have := hsT i; have := hT0 i; have := ht0 i; linarith
  -- the noise channels
  set N : (i : Fin n) → (Matrix A A ℂ →ₗ[ℂ] Matrix (B i) (B i) ℂ) := fun i =>
    ((s⁻¹ : ℝ) : ℂ) • ((t i : ℂ) • Q i + (r : ℂ) • M i + ((T i : ℝ) : ℂ) • repl (b0 i)) with hNdef
  have hN : ∀ i, IsChannel (N i) := by
    intro i
    refine ⟨isCP_smul _ (inv_nonneg.mpr hs0) _ (isCP_add _ _ (isCP_add _ _
      (isCP_smul _ (ht0 i).le _ (hQ i).1) (isCP_smul _ hr0 _ (hM i).1))
      (isCP_smul _ (hT0 i) _ (isChannel_repl _).1)), fun ρ => ?_⟩
    simp only [hNdef, LinearMap.smul_apply, LinearMap.add_apply, Matrix.trace_smul,
      Matrix.trace_add, (hQ i).2 ρ, (hM i).2 ρ, (isChannel_repl (A := A) (b0 i)).2 ρ, smul_eq_mul]
    have hsp := hspos i
    have e : ((s⁻¹ : ℝ) : ℂ) * ((t i : ℂ) * ρ.trace + (r : ℂ) * ρ.trace + ((T i : ℝ) : ℂ) * ρ.trace)
        = ((s⁻¹ * (t i + r + T i) : ℝ) : ℂ) * ρ.trace := by push_cast; ring
    rw [e, show s⁻¹ * (t i + r + T i) = 1 by
      rw [show t i + r + T i = s by rw [hsdef]; linarith [hsT i]]; field_simp]
    simp
  -- the new joint channel
  set J' : Matrix A A ℂ →ₗ[ℂ] Matrix ((j : Fin n) → B j) ((j : Fin n) → B j) ℂ :=
    (((1 + s)⁻¹ : ℝ) : ℂ) • ((((1 + r) : ℝ) : ℂ) • J +
      ∑ j, ((t j : ℝ) : ℂ) • (conjMap (Wemb b0 j)).comp (P j)) with hJ'def
  have hJ' : IsChannel J' := by
    refine ⟨isCP_smul _ (by positivity) _ (isCP_add _ _ (isCP_smul _ (by linarith) _ hJ.1)
      (isCP_sum _ _ fun j _ => isCP_smul _ (ht0 j).le _ (isCP_comp _ _ (isCP_conj _) (hP j).1))),
      fun ρ => ?_⟩
    simp only [hJ'def, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.comp_apply, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sum, trace_conjW,
      (hP _).2 ρ, hJ.2 ρ, smul_eq_mul]
    rw [← Finset.sum_mul]
    have e : (((1 + s)⁻¹ : ℝ) : ℂ) * ((((1 + r) : ℝ) : ℂ) * ρ.trace + (∑ j, ((t j : ℝ) : ℂ)) * ρ.trace)
        = (((1 + s)⁻¹ * (1 + r + ∑ j, t j) : ℝ) : ℂ) * ρ.trace := by push_cast; ring
    rw [e, show (1 + s)⁻¹ * (1 + r + ∑ j, t j) = 1 by
      rw [show 1 + r + ∑ j, t j = 1 + s by rw [hsdef]; ring]; field_simp]
    simp
  refine ⟨hs0, N, hN, J', hJ', fun i => ?_⟩
  apply LinearMap.ext; intro ρ
  have hsp := hspos i
  have hJmρ : marginal i J ρ = (1 + (r : ℂ))⁻¹ • (Ξ i ρ + (r : ℂ) • M i ρ) := by
    rw [hJm i]; rfl
  have hΛρ : Λ i ρ = Ξ i ρ + ((t i : ℝ) : ℂ) • (P i ρ - Q i ρ) := by
    have := congrArg (fun F => F ρ) (hPQ i)
    simp only [LinearMap.sub_apply, LinearMap.smul_apply] at this
    rw [← this]; abel
  have e1 : marginal i J' ρ = (((1 + s)⁻¹ : ℝ) : ℂ) • ((((1 + r) : ℝ) : ℂ) • marginal i J ρ +
      (((t i : ℝ) : ℂ) • P i ρ + ((T i : ℝ) : ℂ) • repl (A := A) (b0 i) ρ)) := by
    show ptraceExcept i (J' ρ) = _
    simp only [hJ'def, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.comp_apply, map_smul, map_add, map_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ptrace_conjW_same]
    have h : ∀ j ∈ Finset.univ.erase i, ((t j : ℝ) : ℂ) •
        ptraceExcept i (conjMap (Wemb b0 j) (P j ρ)) = ((t j : ℝ) : ℂ) • repl (A := A) (b0 i) ρ := by
      intro j hj
      rw [ptrace_conjW_other b0 j i (Finset.ne_of_mem_erase hj), (hP j).2 ρ, ← repl_apply]
    rw [Finset.sum_congr rfl h, ← Finset.sum_smul]
    have hT : (∑ j ∈ Finset.univ.erase i, ((t j : ℝ) : ℂ)) = ((T i : ℝ) : ℂ) := by
      simp only [hTdef]; push_cast; rfl
    rw [hT]
    rfl
  rw [e1, hJmρ]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, hNdef]
  rw [hΛρ, smul_smul ((((1 + r) : ℝ) : ℂ)) ((1 + (r : ℂ))⁻¹), smul_smul ((s : ℂ)) (((s⁻¹ : ℝ)) : ℂ)]
  have c1 : (((1 + r) : ℝ) : ℂ) * (1 + (r : ℂ))⁻¹ = 1 := by
    have : (1 + (r : ℂ)) ≠ 0 := by
      rw [show (1 + (r : ℂ)) = ((1 + r : ℝ) : ℂ) by push_cast; ring]
      exact_mod_cast (by linarith : (1 + r) ≠ 0)
    push_cast; field_simp
  have c2 : (s : ℂ) * (((s⁻¹ : ℝ)) : ℂ) = 1 := by
    have : (s : ℂ) ≠ 0 := by exact_mod_cast hsp.ne'
    push_cast; field_simp
  have c3 : (((1 + s)⁻¹ : ℝ) : ℂ) = (1 + (s : ℂ))⁻¹ := by push_cast; ring
  rw [c1, c2, c3, one_smul, one_smul]
  congr 1
  rw [smul_sub]
  abel

lemma onesided (Λ Ξ : (i : Fin n) → (Matrix A A ℂ →ₗ[ℂ] Matrix (B i) (B i) ℂ))
    (hΛ : ∀ i, IsChannel (Λ i)) (hΞ : ∀ i, IsChannel (Ξ i)) :
    RoI Λ ≤ RoI Ξ + (∑ i, diamondNorm (Λ i - Ξ i)) / 2 := by
  apply le_of_forall_pos_le_add
  intro η hη
  set η' := η / ((n : ℝ) + 1) with hη'
  have hη'0 : 0 < η' := by positivity
  have hnη : (n : ℝ) * η' ≤ η := by
    rw [hη', mul_div_assoc']
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have key : ∀ r ∈ feas Ξ, RoI Λ - ((∑ i, diamondNorm (Λ i - Ξ i)) / 2 + n * η') ≤ r := by
    intro r hr
    have hmem := step Λ Ξ hΛ hΞ r hr (fun i => diamondNorm (Λ i - Ξ i) / 2 + η')
      (fun i => by linarith)
    have h1 : RoI Λ ≤ r + ∑ i, (diamondNorm (Λ i - Ξ i) / 2 + η') := by
      rw [roi_eq]; exact csInf_le ⟨0, fun x hx => hx.1⟩ hmem
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div] at h1
    linarith
  have h2 := le_csInf (feas_nonempty Ξ hΞ) key
  rw [← roi_eq] at h2
  linarith


end Assembly

end P6W

open T1W P6W in
/-- arXiv:2605.11924v3, **Proposition 6** (the RoI is ½-Lipschitz in the diamond norm). -/
theorem solution {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    {n : ℕ} {B : Fin n → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    (Λ Ξ : (i : Fin n) → (Matrix A A ℂ →ₗ[ℂ] Matrix (B i) (B i) ℂ))
    (hΛ : ∀ i, IsChannel (Λ i)) (hΞ : ∀ i, IsChannel (Ξ i)) :
    2 * |RoI Λ - RoI Ξ| ≤ ∑ i, diamondNorm (Λ i - Ξ i) := by
  have h1 := onesided Λ Ξ hΛ hΞ
  have h2 := onesided Ξ Λ hΞ hΛ
  have hsym : ∑ i, diamondNorm (Ξ i - Λ i) = ∑ i, diamondNorm (Λ i - Ξ i) :=
    Finset.sum_congr rfl fun i _ => by rw [← neg_sub, diamond_neg]
  rw [hsym] at h2
  have h3 : |RoI Λ - RoI Ξ| ≤ (∑ i, diamondNorm (Λ i - Ξ i)) / 2 :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  linarith

