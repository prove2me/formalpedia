-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Dependency50.P06.tester_realization
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:22:42.457741+00:00
-- url     : https://prove2.me/submissions/9a4d8508-d7dc-43a3-ab62-6024e39b860d

import Definitions.hex_92.hex_0c.Def_QAlgorithms_Papers_Independent_Dependency50_P06

noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder

namespace QAlgorithms.Papers.Independent.Dependency50.P06

attribute [local instance] Classical.propDecidable Classical.decEq

open QAlgorithms.Papers.Independent.Information100.P22 (Op mixed)

open QAlgorithms.Papers.Independent.Information100.P34 (choi)

theorem psd_factor {n : Type} [Fintype n] (J : Matrix n n ℂ) (h : J.PosSemidef) :
    ∃ B : Matrix n n ℂ, J = Bᴴ * B := by
  have hn : (0 : Matrix n n ℂ) ≤ J := Matrix.nonneg_iff_posSemidef.mpr h
  refine ⟨CFC.sqrt J, ?_⟩
  have h1 : (CFC.sqrt J)ᴴ = CFC.sqrt J := (CFC.sqrt_nonneg J).isSelfAdjoint
  rw [h1]
  exact (CFC.sqrt_mul_sqrt_self J hn).symm

theorem linearFromChoi_apply {I O : Type} [Fintype I] (J : Op (I × O)) (X : Op I) (o o' : O) :
    linearFromChoi J X o o' = ∑ a, ∑ a', X a a' * J (a, o) (a', o') := rfl

theorem choi_linearFromChoi {I O : Type} [Fintype I] [DecidableEq I] (J : Op (I × O)) :
    choi (linearFromChoi J) = J := by
  ext p q
  obtain ⟨i, o⟩ := p
  obtain ⟨i', o'⟩ := q
  show linearFromChoi J (Matrix.single i i' 1) o o' = _
  rw [linearFromChoi_apply]
  simp [Matrix.single_apply, ite_and, Finset.sum_ite_eq]

theorem isChannel_linearFromChoi {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] (J : Op (I × O))
    (hJ : J.PosSemidef) (htr : ∀ a a', ∑ o, J (a, o) (a', o) = if a = a' then 1 else 0) :
    IsChannel (linearFromChoi J) := by
  obtain ⟨B, hB⟩ := psd_factor J hJ
  let e := Fintype.equivFin (I × O)
  let E : Fin (Fintype.card (I × O)) → Matrix O I ℂ := fun k => Matrix.of fun o i => conj (B (e.symm k) (i, o))
  have hJe : ∀ x y, J x y = ∑ k : Fin (Fintype.card (I × O)), conj (B (e.symm k) x) * B (e.symm k) y := by
    intro x y
    rw [hB]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
    exact (Equiv.sum_comp e.symm (fun k => conj (B k x) * B k y)).symm
  refine ⟨Fintype.card (I × O), E, ?_, ?_⟩
  · unfold IsKrausFamily
    ext a a'
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, E, Complex.star_def,
      Complex.conj_conj, Matrix.one_apply, Matrix.of_apply]
    rw [Finset.sum_comm]
    have h1 : ∀ y : O, ∑ x : Fin (Fintype.card (I × O)), B (e.symm x) (a, y) * conj (B (e.symm x) (a', y)) = J (a', y) (a, y) := by
      intro y
      rw [hJe]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [h1]
    rw [htr a' a]
    simp [eq_comm]
  · intro X
    ext o o'
    rw [linearFromChoi_apply]
    simp only [krausApply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, E,
      Complex.star_def, Complex.conj_conj, Matrix.of_apply]
    simp_rw [hJe, Finset.mul_sum, Finset.sum_mul]
    have s1 : ∀ a : I, ∑ a' : I, ∑ k : Fin (Fintype.card (I × O)), X a a' * (conj (B (e.symm k) (a, o)) * B (e.symm k) (a', o'))
        = ∑ k : Fin (Fintype.card (I × O)), ∑ a' : I, X a a' * (conj (B (e.symm k) (a, o)) * B (e.symm k) (a', o')) :=
      fun a => Finset.sum_comm
    simp_rw [s1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring


theorem psd_col_zero {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (h : M.PosSemidef) (i : n)
    (h0 : M i i = 0) (j : n) : M j i = 0 := by
  have h1 := (h.dotProduct_mulVec_zero_iff (Pi.single i 1)).mp (by
    simp [Matrix.mulVec_single_one, h0, dotProduct_single])
  have := congrFun h1 j
  simpa [Matrix.mulVec_single_one] using this

section Rot
variable {A0 A1 B0 : Type} [Fintype A0] [Fintype A1] [Fintype B0]

def rotK (U : Matrix B0 B0 ℂ) : Matrix ((A0 × A1) × B0) ((A0 × A1) × B0) ℂ :=
  Matrix.of fun x y => if x.1 = y.1 then U x.2 y.2 else 0

def rotM (U : Matrix B0 B0 ℂ) (M : Op ((A0 × A1) × B0)) : Op ((A0 × A1) × B0) :=
  (rotK U)ᴴ * M * rotK U

theorem rotM_apply (U : Matrix B0 B0 ℂ) (M : Op ((A0 × A1) × B0)) (x y : (A0 × A1) × B0) :
    rotM U M x y = ∑ c, ∑ c', conj (U c x.2) * M (x.1, c) (y.1, c') * U c' y.2 := by
  obtain ⟨⟨a0, a1⟩, x2⟩ := x
  obtain ⟨⟨b0, b1⟩, y2⟩ := y
  simp [rotM, rotK, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul, ite_and]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Finset.sum_eq_single a0 (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single a1 (fun b _ hb => by simp [hb]) (by simp)]
  simp


theorem rotK_mul_apply (U : Matrix B0 B0 ℂ) (X : Op ((A0 × A1) × B0)) (x y : (A0 × A1) × B0) :
    (rotK (A0 := A0) (A1 := A1) U * X * (rotK (A0 := A0) (A1 := A1) U)ᴴ) x y = ∑ r, ∑ s, U x.2 r * X (x.1, r) (y.1, s) * conj (U y.2 s) := by
  obtain ⟨⟨a0, a1⟩, x2⟩ := x
  obtain ⟨⟨b0, b1⟩, y2⟩ := y
  simp [rotK, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul, ite_and]
  rw [Finset.sum_eq_single b0 (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  rw [Finset.sum_eq_single b1 (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  rw [Finset.sum_comm]
  simp

theorem rotK_mul_conj (U : Matrix B0 B0 ℂ) (hU : U * Uᴴ = 1) :
    rotK (A0 := A0) (A1 := A1) U * (rotK U)ᴴ = 1 := by
  ext ⟨⟨a0, a1⟩, x2⟩ ⟨⟨b0, b1⟩, y2⟩
  have := rotK_mul_apply (A0 := A0) (A1 := A1) U 1 ((a0, a1), x2) ((b0, b1), y2)
  rw [Matrix.mul_one] at this
  rw [this]
  have h1 : ∑ r, U x2 r * conj (U y2 r) = if x2 = y2 then 1 else 0 := by
    have := congrFun (congrFun hU x2) y2
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp only [Matrix.one_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, ite_and]
  by_cases h0 : a0 = b0
  · by_cases h2 : a1 = b1
    · simp only [h0, h2, if_true]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      exact h1
    · simp [h2]
  · simp [h0]


theorem rotM_recon (U : Matrix B0 B0 ℂ) (hU : U * Uᴴ = 1) (M : Op ((A0 × A1) × B0))
    (x y : (A0 × A1) × B0) :
    M x y = ∑ r, ∑ s, U x.2 r * rotM U M (x.1, r) (y.1, s) * conj (U y.2 s) := by
  have h := rotK_mul_apply (A0 := A0) (A1 := A1) U (rotM U M) x y
  have h2 : rotK (A0 := A0) (A1 := A1) U * rotM U M * (rotK U)ᴴ = M := by
    unfold rotM
    have hK := rotK_mul_conj (A0 := A0) (A1 := A1) U hU
    calc rotK U * ((rotK U)ᴴ * M * rotK U) * (rotK U)ᴴ
        = (rotK U * (rotK U)ᴴ) * M * (rotK U * (rotK U)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [hK]; simp
  rw [← h]
  rw [h2]

theorem rotM_psd (U : Matrix B0 B0 ℂ) (M : Op ((A0 × A1) × B0)) (hM : M.PosSemidef) :
    (rotM (A1 := A1) U M).PosSemidef := hM.conjTranspose_mul_mul_same _

theorem rotM_marg (U D ρ : Matrix B0 B0 ℂ) (hρ : ρ = U * D * Uᴴ) (hU : Uᴴ * U = 1)
    (M : Op ((A0 × A1) × B0)) (hm : testerMarginal M = Matrix.kronecker (1 : Op A0) ρ)
    (a0 a0' : A0) (b b' : B0) :
    ∑ a1, rotM U M ((a0, a1), b) ((a0', a1), b') = if a0 = a0' then D b b' else 0 := by
  have h1 : (Uᴴ * ρ * U) b b' = D b b' := by
    rw [hρ]
    have : Uᴴ * (U * D * Uᴴ) * U = D := by
      calc Uᴴ * (U * D * Uᴴ) * U = (Uᴴ * U) * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = D := by rw [hU]; simp
    rw [this]
  simp_rw [rotM_apply]
  have h2 : ∀ c c', ∑ a1, M ((a0, a1), c) ((a0', a1), c') = testerMarginal M (a0, c) (a0', c') := fun c c' => rfl
  have h3 : ∑ a1 : A1, ∑ c, ∑ c', conj (U c b) * M ((a0, a1), c) ((a0', a1), c') * U c' b'
      = ∑ c, ∑ c', conj (U c b) * (∑ a1, M ((a0, a1), c) ((a0', a1), c')) * U c' b' := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ => ?_
    simp [Finset.mul_sum, Finset.sum_mul]
  rw [h3]
  simp_rw [h2, hm]
  rw [← h1]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Matrix.kronecker_apply,
    Matrix.one_apply]
  by_cases h : a0 = a0'
  · simp [h, Finset.sum_mul]
    exact Finset.sum_comm
  · simp [h]


theorem rotM_zero (U D ρ : Matrix B0 B0 ℂ) (hρ : ρ = U * D * Uᴴ) (hU : Uᴴ * U = 1)
    (M : Op ((A0 × A1) × B0)) (hM : M.PosSemidef)
    (hm : testerMarginal M = Matrix.kronecker (1 : Op A0) ρ) (b : B0) (hb : D b b = 0)
    (x y : (A0 × A1) × B0) (h : y.2 = b ∨ x.2 = b) : rotM U M x y = 0 := by
  have hP := rotM_psd (A1 := A1) U M hM
  have hdiag : ∀ p : A0 × A1, rotM U M (p, b) (p, b) = 0 := by
    intro p
    have hs := rotM_marg U D ρ hρ hU M hm p.1 p.1 b b
    simp only [if_true, hb] at hs
    have hnn : ∀ a1 ∈ (Finset.univ : Finset A1), 0 ≤ rotM U M ((p.1, a1), b) ((p.1, a1), b) :=
      fun a1 _ => hP.diag_nonneg
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hs p.2 (Finset.mem_univ _)
    exact this
  have hcol : ∀ x p, rotM U M x (p, b) = 0 := fun x p => psd_col_zero _ hP (p, b) (hdiag p) x
  rcases h with h | h
  · obtain ⟨p, y2⟩ := y
    simp only at h
    subst h
    exact hcol x p
  · obtain ⟨p, x2⟩ := x
    simp only at h
    subst h
    have := hP.1.apply (p, x2) y
    rw [← this, hcol y p]
    simp

end Rot


section Main
variable {A0 A1 B0 : Type} [Fintype A0] [Fintype A1] [Fintype B0]

def gfun (c : B0 → ℝ) (b : B0) : ℂ := if c b = 0 then 0 else (((Real.sqrt (c b))⁻¹ : ℝ) : ℂ)

def Jmat (c : B0 → ℝ) (Mt : Op ((A0 × A1) × B0)) : Op ((A0 × A1) × B0) :=
  (Matrix.diagonal fun x : (A0 × A1) × B0 => gfun c x.2)ᴴ * Mt *
      (Matrix.diagonal fun x : (A0 × A1) × B0 => gfun c x.2) +
    Matrix.diagonal fun x : (A0 × A1) × B0 => if c x.2 = 0 then ((Fintype.card A1 : ℂ))⁻¹ else 0

theorem conj_gfun (c : B0 → ℝ) (b : B0) : conj (gfun c b) = gfun c b := by
  unfold gfun; split_ifs <;> simp

theorem Jmat_apply (c : B0 → ℝ) (Mt : Op ((A0 × A1) × B0)) (x y : (A0 × A1) × B0) :
    Jmat c Mt x y = gfun c x.2 * Mt x y * gfun c y.2 +
      (if x = y then (if c x.2 = 0 then ((Fintype.card A1 : ℂ))⁻¹ else 0) else 0) := by
  simp [Jmat, Matrix.diagonal_apply, Matrix.mul_apply, Matrix.add_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, conj_gfun]

theorem Jmat_psd (c : B0 → ℝ) (hc : ∀ b, 0 ≤ c b) (Mt : Op ((A0 × A1) × B0)) (hM : Mt.PosSemidef) :
    (Jmat c Mt).PosSemidef := by
  refine Matrix.PosSemidef.add (hM.conjTranspose_mul_mul_same _) ?_
  rw [Matrix.posSemidef_diagonal_iff]
  intro x
  split_ifs
  · have : ((Fintype.card A1 : ℂ))⁻¹ = ((((Fintype.card A1 : ℝ))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [this]
    exact Complex.zero_le_real.mpr (by positivity)
  · exact le_refl _


theorem gfun_sq (c : B0 → ℝ) (hc : ∀ b, 0 ≤ c b) (b : B0) :
    gfun c b * gfun c b * (c b : ℂ) = if c b = 0 then 0 else 1 := by
  unfold gfun
  by_cases h : c b = 0
  · simp [h]
  · have hp : 0 < c b := lt_of_le_of_ne (hc b) (Ne.symm h)
    have hs : Real.sqrt (c b) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    simp only [h, if_false]
    have : ((Real.sqrt (c b))⁻¹ : ℝ) * ((Real.sqrt (c b))⁻¹ : ℝ) * c b = 1 := by
      have := Real.mul_self_sqrt (hc b)
      field_simp
      nlinarith [this]
    exact_mod_cast this

theorem Jmat_trace [Nonempty A1] (c : B0 → ℝ) (hc : ∀ b, 0 ≤ c b) (Mt : Op ((A0 × A1) × B0))
    (hm : ∀ a0 a0' r s, ∑ a1, Mt ((a0, a1), r) ((a0', a1), s) = if a0 = a0' ∧ r = s then (c r : ℂ) else 0)
    (a0 a0' : A0) (r s : B0) :
    ∑ a1, Jmat c Mt ((a0, a1), r) ((a0', a1), s) = if a0 = a0' ∧ r = s then 1 else 0 := by
  simp_rw [Jmat_apply]
  rw [Finset.sum_add_distrib]
  have h1 : ∑ a1 : A1, gfun c r * Mt ((a0, a1), r) ((a0', a1), s) * gfun c s
      = gfun c r * (∑ a1, Mt ((a0, a1), r) ((a0', a1), s)) * gfun c s := by
    simp [Finset.mul_sum, Finset.sum_mul]
  rw [h1, hm]
  have hA : (Fintype.card A1 : ℂ) ≠ 0 := by
    have : 0 < Fintype.card A1 := Fintype.card_pos
    exact_mod_cast this.ne'
  by_cases h : a0 = a0' ∧ r = s
  · obtain ⟨rfl, rfl⟩ := h
    simp only [and_self, if_true]
    have h2 := gfun_sq c hc r
    by_cases hr : c r = 0
    · simp [hr, hA]
    · simp [hr] at h2 ⊢
      rw [← h2]; ring
  · simp only [h, if_false, mul_zero, zero_mul, zero_add]
    apply Finset.sum_eq_zero
    intro a1 _
    rw [if_neg]
    intro hh
    apply h
    simp only [Prod.mk.injEq] at hh
    exact ⟨hh.1.1, hh.2⟩


theorem Jmat_recon (U : Matrix B0 B0 ℂ) (c : B0 → ℝ) (hc : ∀ b, 0 ≤ c b)
    (M Mt : Op ((A0 × A1) × B0))
    (hrecon : ∀ x y : (A0 × A1) × B0,
      M x y = ∑ r, ∑ s, U x.2 r * Mt (x.1, r) (y.1, s) * conj (U y.2 s))
    (hz : ∀ r, c r = 0 → ∀ x y : (A0 × A1) × B0, (y.2 = r ∨ x.2 = r) → Mt x y = 0)
    (x y : (A0 × A1) × B0) :
    M x y = ∑ r, ∑ s, (U x.2 r * ((Real.sqrt (c r) : ℝ) : ℂ)) * Jmat c Mt (x.1, r) (y.1, s) *
      conj (U y.2 s * ((Real.sqrt (c s) : ℝ) : ℂ)) := by
  rw [hrecon]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [Jmat_apply]
  by_cases hr : c r = 0
  · have h0 := hz r hr (x.1, r) (y.1, s) (Or.inr rfl)
    simp [h0, hr]
  by_cases hs : c s = 0
  · have h0 := hz s hs (x.1, r) (y.1, s) (Or.inl rfl)
    simp [h0, hs]
  have hr' : Real.sqrt (c r) ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne (hc r) (Ne.symm hr))).ne'
  have hs' : Real.sqrt (c s) ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne (hc s) (Ne.symm hs))).ne'
  simp only [gfun, hr, hs, if_false, hr, Complex.conj_ofReal, map_mul]
  simp only [ite_self, add_zero]
  have h1 : ((Real.sqrt (c r) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr'
  have h2 : ((Real.sqrt (c s) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs'
  push_cast
  field_simp

end Main

theorem spec {B0 : Type} [Fintype B0] [DecidableEq B0] (ρ : Matrix B0 B0 ℂ) (hρ : ρ.PosSemidef) :
    ∃ (U : Matrix B0 B0 ℂ) (c : B0 → ℝ), U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ (∀ b, 0 ≤ c b) ∧
      ρ = U * Matrix.diagonal (fun b => (c b : ℂ)) * Uᴴ ∧ ρ.trace = ∑ b, (c b : ℂ) := by
  have hH := hρ.1
  refine ⟨(hH.eigenvectorUnitary : Matrix B0 B0 ℂ), hH.eigenvalues, ?_, ?_, hρ.eigenvalues_nonneg, ?_, ?_⟩
  · have := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  · have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  · conv_lhs => rw [hH.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
  · rw [hH.trace_eq_sum_eigenvalues]
    simp

theorem tester_main {A0 A1 B0 : Type} [Fintype A0] [Fintype A1] [Fintype B0]
    [Nonempty A0] [Nonempty A1] [Nonempty B0]
    (M : Op ((A0 × A1) × B0)) (hM : M.PosSemidef) (rho : Op B0) (hrho : IsDensityMatrix rho)
    (hmarg : testerMarginal M = Matrix.kronecker (1 : Op A0) rho) :
    ∃ r0 r1 : ℕ, 0 < r0 ∧ 0 < r1 ∧
      ∃ N : QMap (Fin r0 × A0) (Fin r1 × A1), IsChannel N ∧
        ∃ sigma : Op (Fin r0 × B0), IsDensityMatrix sigma ∧ M = linkedTester N sigma := by
  obtain ⟨U, c, hU2, hU1, hc, hρ, htr⟩ := spec rho hrho.1
  have hsum : ∑ b, (c b : ℂ) = 1 := by rw [← htr]; exact hrho.2
  set D : Matrix B0 B0 ℂ := Matrix.diagonal (fun b => (c b : ℂ)) with hD
  set Mt : Op ((A0 × A1) × B0) := rotM U M with hMt
  have hMtP : Mt.PosSemidef := rotM_psd U M hM
  have hm' : ∀ a0 a0' r s, ∑ a1, Mt ((a0, a1), r) ((a0', a1), s) =
      if a0 = a0' ∧ r = s then (c r : ℂ) else 0 := by
    intro a0 a0' r s
    rw [hMt, rotM_marg U D rho hρ hU1 M hmarg]
    by_cases h1 : a0 = a0' <;> by_cases h2 : r = s <;> simp [hD, h1, h2, Matrix.diagonal_apply]
  have hz : ∀ r, c r = 0 → ∀ x y : (A0 × A1) × B0, (y.2 = r ∨ x.2 = r) → Mt x y = 0 := by
    intro r hr x y h
    exact rotM_zero U D rho hρ hU1 M hM hmarg r (by simp [hD, hr]) x y h
  have hrecon := rotM_recon (A0 := A0) (A1 := A1) U hU2 M
  obtain ⟨r0, ε, hr0⟩ : ∃ r0 : ℕ, ∃ ε : B0 ≃ Fin r0, 0 < r0 :=
    ⟨_, Fintype.equivFin B0, Fintype.card_pos⟩
  let e : (Fin r0 × A0) × (Fin 1 × A1) → (A0 × A1) × B0 := fun p => ((p.1.2, p.2.2), ε.symm p.1.1)
  set J : Op ((Fin r0 × A0) × (Fin 1 × A1)) := (Jmat c Mt).submatrix e e with hJ
  have hJP : J.PosSemidef := (Jmat_psd c hc Mt hMtP).submatrix e
  have hJtr : ∀ a a' : Fin r0 × A0, ∑ o : Fin 1 × A1, J (a, o) (a', o) = if a = a' then 1 else 0 := by
    intro a a'
    rw [Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Finset.sum_singleton, hJ, Matrix.submatrix_apply, e]
    rw [Jmat_trace c hc Mt hm' a.2 a'.2 (ε.symm a.1) (ε.symm a'.1)]
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := a'
    simp [and_comm]
  refine ⟨r0, 1, hr0, one_pos, linearFromChoi J, isChannel_linearFromChoi J hJP hJtr, ?_⟩
  let psi : Fin r0 × B0 → ℂ := fun p => U p.2 (ε.symm p.1) * ((Real.sqrt (c (ε.symm p.1)) : ℝ) : ℂ)
  refine ⟨Matrix.vecMulVec psi (star psi), ⟨Matrix.posSemidef_vecMulVec_self_star psi, ?_⟩, ?_⟩
  · have hcol : ∀ r' : B0, ∑ b, U b r' * conj (U b r') = 1 := by
      intro r'
      have := congrFun (congrFun hU1 r') r'
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Matrix.one_apply, if_true] at this
      rw [← this]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have hsq : ∀ r' : B0, (((Real.sqrt (c r') : ℝ) : ℂ)) * conj ((Real.sqrt (c r') : ℝ) : ℂ) = (c r' : ℂ) := by
      intro r'
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hc r')]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def]
    rw [Fintype.sum_prod_type]
    rw [← Equiv.sum_comp ε (fun r => ∑ b : B0, psi (r, b) * conj (psi (r, b)))]
    rw [← hsum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    simp only [psi, Equiv.symm_apply_apply, map_mul]
    rw [← hsq r', ← mul_one (((Real.sqrt (c r') : ℝ) : ℂ) * conj ((Real.sqrt (c r') : ℝ) : ℂ)), ← hcol r',
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  · ext ⟨⟨a0, a1⟩, b⟩ ⟨⟨a0', a1'⟩, b'⟩
    rw [Jmat_recon U c hc M Mt hrecon hz ((a0, a1), b) ((a0', a1'), b')]
    simp only [linkedTester, choi_linearFromChoi, Finset.univ_unique, Finset.sum_singleton]
    rw [← Equiv.sum_comp ε (fun r => ∑ s : Fin r0, _)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Equiv.sum_comp ε (fun s => _)]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hJ, Matrix.submatrix_apply, e, Matrix.vecMulVec_apply, psi, Pi.star_apply,
      Complex.star_def, Equiv.symm_apply_apply]
    ring


end QAlgorithms.Papers.Independent.Dependency50.P06

open QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P06

attribute [local instance] Classical.propDecidable Classical.decEq

open QAlgorithms.Papers.Independent.Information100.P22 (Op mixed)

open QAlgorithms.Papers.Independent.Information100.P34 (choi)

section QuantumResults

variable {A0 A1 B0 B1 : Type}

variable [Fintype A0] [Fintype A1] [Fintype B0] [Fintype B1]

variable [hA0 : Nonempty A0] [hA1 : Nonempty A1] [hB0 : Nonempty B0] [hB1 : Nonempty B1]

theorem solution [Nonempty A0] [Nonempty A1] [Nonempty B0] (M : Op ((A0 × A1) × B0)) (hM : M.PosSemidef)
    (rho : Op B0) (hrho : IsDensityMatrix rho)
    (hmarg : testerMarginal M = Matrix.kronecker (1 : Op A0) rho) :
    ∃ r0 r1 : ℕ, 0 < r0 ∧ 0 < r1 ∧
      ∃ N : QMap (Fin r0 × A0) (Fin r1 × A1), IsChannel N ∧
        ∃ sigma : Op (Fin r0 × B0), IsDensityMatrix sigma ∧ M = linkedTester N sigma :=
  tester_main M hM rho hrho hmarg

end QuantumResults

end
