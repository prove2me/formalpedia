-- Prove2me | solution 1 for SuperactivatedCheating.StateConversion.conversion_criterion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:04:38.081898+00:00
-- url     : https://prove2.me/submissions/d5b51b2b-f326-4c9f-998d-abb2a00c3df6

import Mathlib
import Definitions.hex_05.hex_9d.Def_SuperactivatedCheating_StateConversion_GameSC
import Theorems.hex_fb.hex_59.Thm_SuperactivatedCheating_StateConversion_perfect_strategy_of_factorization

open Matrix Polynomial
open scoped ComplexConjugate ComplexOrder

namespace SCConvE
open SuperactivatedCheating.StateConversion

theorem mul_pureState_mul {ι κ : Type*} [Fintype ι] [Fintype κ] (K : Matrix κ ι ℂ)
    (ψ : ι → ℂ) : K * pureState ψ * Kᴴ = pureState (K *ᵥ ψ) := by
  ext x y
  simp only [Matrix.mul_apply, pureState, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
    RCLike.star_def]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem quad_pureState {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    star u ⬝ᵥ (pureState v *ᵥ u) = (star u ⬝ᵥ v) * conj (star u ⬝ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, pureState, Matrix.of_apply, Pi.star_apply,
    RCLike.star_def, map_sum, map_mul, Complex.conj_conj, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem quad_sum {ι K : Type*} [Fintype ι] [Fintype K] (M : K → Matrix ι ι ℂ) (u : ι → ℂ) :
    star u ⬝ᵥ ((∑ k, M k) *ᵥ u) = ∑ k, star u ⬝ᵥ (M k *ᵥ u) := by
  rw [Matrix.sum_mulVec, dotProduct_sum]

theorem prop_of_sum_pure {ι K : Type*} [Fintype ι] [Fintype K] (w : K → ι → ℂ) (φ : ι → ℂ)
    (h : ∑ k, pureState (w k) = pureState φ) :
    ∀ x : ι → ℂ, ∑ j, (star x ⬝ᵥ w j) * conj (star x ⬝ᵥ w j) =
      (star x ⬝ᵥ φ) * conj (star x ⬝ᵥ φ) := by
  intro x
  have := congrArg (fun M => star x ⬝ᵥ (M *ᵥ x)) h
  simpa only [quad_sum, quad_pureState] using this

theorem star_dot_comm {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    star u ⬝ᵥ v = conj (star v ⬝ᵥ u) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, map_sum, map_mul, Complex.conj_conj]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem prop_of_sum_pure' {ι K : Type*} [Fintype ι] [Fintype K] (w : K → ι → ℂ) (φ : ι → ℂ)
    (h : ∑ k, pureState (w k) = pureState φ) (hφ : star φ ⬝ᵥ φ = 1) (k : K) :
    w k = (star φ ⬝ᵥ w k) • φ := by
  set c := star φ ⬝ᵥ w k with hc
  set u := w k - c • φ with hu
  have huφ : star u ⬝ᵥ φ = 0 := by
    rw [hu, star_sub, star_smul, sub_dotProduct, smul_dotProduct, hφ, star_dot_comm (w k) φ]
    simp [hc]
  have hQ := prop_of_sum_pure w φ h u
  rw [huφ, zero_mul] at hQ
  have hsum : ∑ j, Complex.normSq (star u ⬝ᵥ w j) = 0 := by
    have : ∑ j, ((Complex.normSq (star u ⬝ᵥ w j) : ℝ) : ℂ) = 0 := by
      rw [← hQ]; exact Finset.sum_congr rfl fun j _ => (Complex.mul_conj _).symm
    exact_mod_cast this
  have hk : star u ⬝ᵥ w k = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).1 hsum k
      (Finset.mem_univ _)
    exact Complex.normSq_eq_zero.1 this
  have huu : star u ⬝ᵥ u = 0 := by
    conv_lhs => rw [show u = w k - c • φ from hu]
    rw [dotProduct_sub, dotProduct_smul, hk, huφ]; simp
  have := dotProduct_star_self_eq_zero.1 huu
  rw [hu, sub_eq_zero] at this
  exact this

theorem crev_comm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) (B : Matrix n m ℂ) : (A * B).charpolyRev = (B * A).charpolyRev := by
  unfold Matrix.charpolyRev
  rw [Matrix.map_mul, Matrix.map_mul]
  have h1 : (1 : Matrix m m ℂ[X]) - (X : ℂ[X]) • (A.map C * B.map C) =
      1 + (-(X : ℂ[X]) • A.map C) * B.map C := by
    rw [Matrix.smul_mul, neg_smul, sub_eq_add_neg]
  have h2 : (1 : Matrix n n ℂ[X]) - (X : ℂ[X]) • (B.map C * A.map C) =
      1 + B.map C * (-(X : ℂ[X]) • A.map C) := by
    rw [Matrix.mul_smul, neg_smul, sub_eq_add_neg]
  rw [h1, h2, det_one_add_mul_comm]

theorem crev_diag {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℂ) :
    (diagonal d).charpolyRev = ∏ i, (1 - X * C (d i)) := by
  unfold Matrix.charpolyRev
  rw [diagonal_map (map_zero C)]
  have : (1 : Matrix n n ℂ[X]) - (X : ℂ[X]) • diagonal (fun i => C (d i)) =
      diagonal (fun i => 1 - X * C (d i)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [this, det_diagonal]

theorem roots_one_sub (a : ℂ) : (1 - X * C a).roots = if a = 0 then 0 else {a⁻¹} := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [if_neg ha]
    have : (1 - X * C a : ℂ[X]) = C (-a) * (X - C a⁻¹) := by
      rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ ha]; simp only [C_neg, C_1]; ring
    rw [this, roots_C_mul _ (by simpa using ha), roots_X_sub_C]

theorem roots_prod_one_sub {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    (∏ i, (1 - X * C (f i))).roots =
      ((Finset.univ.val.map f).filter (· ≠ 0)).map (·⁻¹) := by
  rw [roots_prod]
  · simp only [roots_one_sub]
    generalize (Finset.univ : Finset ι).val = s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.cons_bind, ih, Multiset.map_cons]
      by_cases ha : f a = 0
      · simp [ha]
      · simp [ha]
  · rw [Finset.prod_ne_zero_iff]
    intro i _ h
    have := congrArg (eval 0) h
    simp at this

theorem filter_eq_of_prod_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → ℂ) (g : κ → ℂ)
    (h : ∏ i, (1 - X * C (f i)) = ∏ j, (1 - X * C (g j))) :
    (Finset.univ.val.map f).filter (· ≠ 0) = (Finset.univ.val.map g).filter (· ≠ 0) := by
  have h2 := congrArg (fun P => P.roots.map (·⁻¹)) h
  simp only [roots_prod_one_sub, Multiset.map_map, Function.comp_def, inv_inv,
    Multiset.map_id'] at h2
  exact h2

theorem eqUpToPerm_of_complex {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → ℝ) (g : κ → ℝ)
    (h : (Finset.univ.val.map (fun i => (f i : ℂ))).filter (· ≠ 0) =
      (Finset.univ.val.map (fun j => (g j : ℂ))).filter (· ≠ 0)) : EqUpToPerm f g := by
  unfold EqUpToPerm
  apply Multiset.map_injective Complex.ofReal_injective
  have e : ∀ (s : Multiset ℝ), (s.filter (· ≠ 0)).map (fun x : ℝ => (x : ℂ)) =
      (s.map (fun x : ℝ => (x : ℂ))).filter (· ≠ 0) := by
    intro s
    rw [Multiset.filter_map]
    congr 1
    apply Multiset.filter_congr
    intro x _
    simp
  rw [e, e, Multiset.map_map, Multiset.map_map]
  exact h

section forward
variable {k l : ℕ} (p : Fin k → ℝ) (q : Fin l → ℝ)

theorem phi_norm (hq : IsProbVec q) : star (phiQ q) ⬝ᵥ phiQ q = 1 := by
  simp only [dotProduct, phiQ, Pi.star_apply, Fintype.sum_prod_type, Fintype.univ_unit,
    Finset.sum_singleton]
  have : ∀ x : Fin l, star ((Real.sqrt (q x) : ℂ)) * (Real.sqrt (q x) : ℂ) = (q x : ℂ) := by
    intro x
    rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hq.1 x)]
  simp only [apply_ite star, star_zero, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, this]
  exact_mod_cast hq.2

theorem w_formula (S : LocalStrategy (Fin k) (Fin k) (Fin l) (Fin l)) (s : Fin S.mA)
    (t : Fin S.mB) (o o' : Fin l) :
    (tensorKraus Unit (S.E s) (S.F t) *ᵥ psiP p) (o, o', ()) =
      ∑ i, S.E s o i * (Real.sqrt (p i) : ℂ) * S.F t o' i := by
  simp only [Matrix.mulVec, dotProduct, tensorKraus, psiP, Matrix.of_apply,
    Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton, if_true, mul_one]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

end forward

theorem forward {k l : ℕ} (p : Fin k → ℝ) (q : Fin l → ℝ) (hp : IsProbVec p) (hq : IsProbVec q)
    (S : LocalStrategy (Fin k) (Fin k) (Fin l) (Fin l))
    (hS : outputState (psiP p) S = pureState (phiQ q)) :
    ∃ (d : ℕ) (r : Fin d → ℝ), IsProbVec r ∧ EqUpToPerm p (vtensor q r) := by
  set φ := phiQ q with hφdef
  let w : Fin S.mA × Fin S.mB → (Fin l × Fin l × Unit → ℂ) := fun jk =>
    tensorKraus Unit (S.E jk.1) (S.F jk.2) *ᵥ psiP p
  have hsum : ∑ jk, pureState (w jk) = pureState φ := by
    rw [← hS]
    unfold outputState QAlgorithms.krausApply
    simp only [mul_pureState_mul, w]
  have hφ : star φ ⬝ᵥ φ = 1 := phi_norm q hq
  let c : Fin S.mA × Fin S.mB → ℂ := fun jk => star φ ⬝ᵥ w jk
  have hw : ∀ jk, w jk = c jk • φ := prop_of_sum_pure' w φ hsum hφ
  have hkey : ∀ (s : Fin S.mA) (t : Fin S.mB) (o o' : Fin l),
      ∑ i, S.E s o i * (Real.sqrt (p i) : ℂ) * S.F t o' i =
        c (s, t) * (if o = o' then (Real.sqrt (q o) : ℂ) else 0) := by
    intro s t o o'
    rw [← w_formula p S s t o o']
    have := congrFun (hw (s, t)) (o, o', ())
    simpa [w, φ, phiQ] using this
  have hc1 : ∑ jk, c jk * conj (c jk) = 1 := by
    have := prop_of_sum_pure w φ hsum φ
    rw [hφ] at this; simpa using this
  -- matrices
  let Vm : Matrix (Fin l × Fin S.mA) (Fin k) ℂ := Matrix.of fun x i => S.E x.2 x.1 i
  let Wm : Matrix (Fin l × Fin S.mB) (Fin k) ℂ := Matrix.of fun y i => S.F y.2 y.1 i
  let Dp : Matrix (Fin k) (Fin k) ℂ := diagonal fun i => (Real.sqrt (p i) : ℂ)
  let Z := Vm * Dp * Wmᵀ
  let C : Matrix (Fin S.mA) (Fin S.mB) ℂ := Matrix.of fun s t => c (s, t)
  have hZ : Z = Matrix.of fun x y => C x.2 y.2 * (if x.1 = y.1 then (Real.sqrt (q x.1) : ℂ) else 0) := by
    ext x y
    simp only [Z, Dp]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Vm, Wm, Matrix.transpose_apply, Matrix.of_apply, C]
    rw [← hkey]
  have hVm : Vmᴴ * Vm = 1 := by
    rw [← S.isKraus_E]
    ext i j
    simp only [Vm, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.sum_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  have hWm : Wmᵀ * Wmᵀᴴ = 1 := by
    ext i j
    have h2 := congrFun (congrFun S.isKraus_F j) i
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply] at h2
    simp only [Wm, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply]
    rw [Finset.sum_comm]
    have : (if i = j then (1:ℂ) else 0) = if j = i then 1 else 0 := by
      by_cases h : i = j <;> simp [h, eq_comm]
    rw [this, ← h2]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun o _ => by ring
  have hZZ1 : Z * Zᴴ = Vm * (diagonal (fun i => (p i : ℂ)) * Vmᴴ) := by
    simp only [Z, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wmᵀ, hWm, Matrix.one_mul, ← Matrix.mul_assoc Dp]
    congr 2
    simp only [Dp, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    rw [Pi.star_apply, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hp.1 i)]
  let H := C * Cᴴ
  have hPSD : H.PosSemidef := posSemidef_self_mul_conjTranspose C
  let hH : H.IsHermitian := hPSD.1
  let U : Matrix (Fin S.mA) (Fin S.mA) ℂ := (hH.eigenvectorUnitary : Matrix _ _ ℂ)
  have hspec : H = U * diagonal (fun s => (hH.eigenvalues s : ℂ)) * star U := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hH.eigenvectorUnitary.2
  let X : Matrix (Fin l × Fin S.mA) (Fin l × Fin S.mA) ℂ :=
    Matrix.of fun x y => if x.1 = y.1 then U x.2 y.2 else 0
  let Λ : Matrix (Fin l × Fin S.mA) (Fin l × Fin S.mA) ℂ :=
    diagonal fun x => ((q x.1 * hH.eigenvalues x.2 : ℝ) : ℂ)
  have hsq : ∀ o : Fin l, (Real.sqrt (q o) : ℂ) * star (Real.sqrt (q o) : ℂ) = (q o : ℂ) := by
    intro o
    rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hq.1 o)]
  have hL : Z * Zᴴ = Matrix.of fun x y => if x.1 = y.1 then (q x.1 : ℂ) * H x.2 y.2 else 0 := by
    rw [hZ]
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type, H]
    by_cases h : x.1 = y.1
    · rw [if_pos h, Finset.sum_eq_single x.1]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [if_pos rfl, if_pos h.symm, star_mul', ← h]
        linear_combination (C x.2 t * star (C y.2 t)) * hsq x.1
      · intro o _ ho
        apply Finset.sum_eq_zero; intro t _
        rw [if_neg (Ne.symm ho)]; simp
      · simp
    · rw [if_neg h]
      apply Finset.sum_eq_zero; intro o _
      apply Finset.sum_eq_zero; intro t _
      by_cases h1 : x.1 = o
      · have h2 : ¬ y.1 = o := fun h2 => h (h1.trans h2.symm)
        rw [if_neg h2]; simp
      · rw [if_neg h1]; simp
  have hHe : ∀ a b, H a b = ∑ t, U a t * (hH.eigenvalues t : ℂ) * star (U b t) := by
    intro a b
    rw [show H a b = (U * diagonal (fun s => (hH.eigenvalues s : ℂ)) * star U) a b from
      congrFun (congrFun hspec a) b, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.star_apply]
  have hR : X * (Λ * Xᴴ) =
      Matrix.of fun x y => if x.1 = y.1 then (q x.1 : ℂ) * H x.2 y.2 else 0 := by
    ext x y
    rw [Matrix.mul_apply]
    simp only [Matrix.diagonal_mul, X, Λ, Matrix.of_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, hHe]
    by_cases h : x.1 = y.1
    · rw [if_pos h, Finset.sum_eq_single x.1]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [if_pos rfl, if_pos h.symm]
        push_cast; ring
      · intro o _ ho
        apply Finset.sum_eq_zero; intro t _
        rw [if_neg (Ne.symm ho)]; simp
      · simp
    · rw [if_neg h]
      apply Finset.sum_eq_zero; intro o _
      apply Finset.sum_eq_zero; intro t _
      by_cases h1 : x.1 = o
      · have h2 : ¬ y.1 = o := fun h2 => h (h1.trans h2.symm)
        rw [if_neg h2]; simp
      · rw [if_neg h1]; simp
  have hXX : Xᴴ * X = 1 := by
    ext x y
    simp only [X, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x.1]
    · by_cases h : x.1 = y.1
      · have hU := congrFun (congrFun hUU x.2) y.2
        rw [Matrix.mul_apply] at hU
        simp only [Matrix.star_apply] at hU
        simp only [h, if_true]
        rw [hU, Matrix.one_apply, Matrix.one_apply]
        by_cases h2 : x.2 = y.2
        · rw [if_pos h2, if_pos (Prod.ext h h2)]
        · rw [if_neg h2, if_neg (fun e => h2 (congrArg Prod.snd e))]
      · rw [Matrix.one_apply, if_neg (fun e => h (congrArg Prod.fst e))]
        apply Finset.sum_eq_zero; intro t _
        simp [h]
    · intro o _ ho
      apply Finset.sum_eq_zero; intro t _
      rw [if_neg ho]; simp
    · simp
  have hpoly : (diagonal fun i => (p i : ℂ)).charpolyRev = Λ.charpolyRev := by
    calc (diagonal fun i => (p i : ℂ)).charpolyRev
        = (diagonal (fun i => (p i : ℂ)) * Vmᴴ * Vm).charpolyRev := by
          rw [Matrix.mul_assoc, hVm, Matrix.mul_one]
      _ = (Vm * (diagonal (fun i => (p i : ℂ)) * Vmᴴ)).charpolyRev := (crev_comm _ _).symm
      _ = (X * (Λ * Xᴴ)).charpolyRev := by rw [← hZZ1, hL, hR]
      _ = (Λ * Xᴴ * X).charpolyRev := crev_comm _ _
      _ = Λ.charpolyRev := by rw [Matrix.mul_assoc, hXX, Matrix.mul_one]
  rw [crev_diag, crev_diag] at hpoly
  have hf := filter_eq_of_prod_eq _ _ hpoly
  refine ⟨S.mA, hH.eigenvalues, ⟨hPSD.eigenvalues_nonneg, ?_⟩, eqUpToPerm_of_complex _ _ hf⟩
  have htr := hH.trace_eq_sum_eigenvalues
  have h1 : H.trace = 1 := by
    rw [← hc1]
    simp only [H, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, C,
      Matrix.of_apply, Fintype.sum_prod_type, RCLike.star_def]
  rw [h1] at htr
  have h3 : ((∑ i, hH.eigenvalues i : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    push_cast; exact htr.symm
  exact Complex.ofReal_injective h3

end SCConvE

open SuperactivatedCheating.StateConversion in
theorem solution {k l : ℕ} (p : Fin k → ℝ) (q : Fin l → ℝ)
    (hp : IsProbVec p) (hq : IsProbVec q) :
    (∃ S : LocalStrategy (Fin k) (Fin k) (Fin l) (Fin l),
        outputState (psiP p) S = pureState (phiQ q)) ↔
      ∃ (d : ℕ) (r : Fin d → ℝ), IsProbVec r ∧ EqUpToPerm p (vtensor q r) := by
  constructor
  · rintro ⟨S, hS⟩
    exact SCConvE.forward p q hp hq S hS
  · rintro ⟨d, r, hr, h⟩
    exact perfect_strategy_of_factorization (R := Unit) p q hp.1 hq r hr h
