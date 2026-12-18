-- Prove2me | solution 1 for QFTLocalOps.main_heralded_implementation
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:12:13.369485+00:00
-- url     : https://prove2.me/submissions/ef9f82a3-ad16-4b7a-8b7b-ab343ba71a74

import Mathlib
import Definitions.hex_c5.hex_e8.Def_QFTLocalOps_Weyl

open QFTLocalOps
open scoped Matrix ComplexOrder

namespace HeraldedAux

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

theorem wmul_W_W (σ : X → X → ℝ) (x y : X) :
    wmul σ (W x) (W y) = weylPhase σ x y • W (x + y) := by
  show ((Finsupp.single x (1:ℂ) : X →₀ ℂ).sum fun x' c =>
      (Finsupp.single y (1:ℂ) : X →₀ ℂ).sum fun y' d =>
        (Finsupp.single (x' + y') (c * d * weylPhase σ x' y') : X →₀ ℂ)) =
      (weylPhase σ x y • (Finsupp.single (x + y) 1 : X →₀ ℂ))
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
  · rw [Finsupp.smul_single, smul_eq_mul]
    simp
  · simp
  · simp

theorem weylPhase_of_zero (σ : X → X → ℝ) (x y : X) (h : σ x y = 0) :
    weylPhase σ x y = 1 := by
  unfold weylPhase
  rw [h]
  simp

theorem conj_wone (σ : X → X → ℝ) (hσ : IsSymplectic σ) (x : X) :
    wmul σ (wmul σ (W x) wone) (W (-x)) = wone := by
  unfold wone
  have h0 : σ x 0 = 0 := (hσ.1 x).map_zero
  have h1 : σ x (-x) = 0 := by rw [(hσ.1 x).map_neg, hσ.2.2.1 x, neg_zero]
  rw [wmul_W_W, weylPhase_of_zero σ x 0 h0, one_smul, add_zero, wmul_W_W,
    weylPhase_of_zero σ x (-x) h1, one_smul, add_neg_cancel]

/-- The map of a Weyl instrument with quadratures `q` and coefficient matrix `Z`. -/
noncomputable def mapZ (σ : X → X → ℝ) {s : ℕ} (q : Fin s → X)
    (Z : Matrix (Fin s) (Fin s) ℂ) (Y : WeylAlg X) : WeylAlg X :=
  ∑ j, ∑ k, Z j k • wmul σ (wmul σ (W (q j)) Y) (W (-q k))

theorem map_eq_mapZ (σ : X → X → ℝ) {A : ℕ} (R : WeylMatrixRep X A) (a : Fin A)
    (Y : WeylAlg X) : R.map σ a Y = mapZ σ R.Q (R.Z a) Y := rfl

theorem mapZ_add (σ : X → X → ℝ) {s : ℕ} (q : Fin s → X)
    (Z₁ Z₂ : Matrix (Fin s) (Fin s) ℂ) (Y : WeylAlg X) :
    mapZ σ q (Z₁ + Z₂) Y = mapZ σ q Z₁ Y + mapZ σ q Z₂ Y := by
  simp only [mapZ, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

theorem mapZ_sub (σ : X → X → ℝ) {s : ℕ} (q : Fin s → X)
    (Z₁ Z₂ : Matrix (Fin s) (Fin s) ℂ) (Y : WeylAlg X) :
    mapZ σ q (Z₁ - Z₂) Y = mapZ σ q Z₁ Y - mapZ σ q Z₂ Y := by
  simp only [mapZ, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem mapZ_smul (σ : X → X → ℝ) {s : ℕ} (q : Fin s → X) (c : ℂ)
    (Z : Matrix (Fin s) (Fin s) ℂ) (Y : WeylAlg X) :
    mapZ σ q (c • Z) Y = c • mapZ σ q Z Y := by
  simp only [mapZ, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem mapZ_zero (σ : X → X → ℝ) {s : ℕ} (q : Fin s → X) (Y : WeylAlg X) :
    mapZ σ q 0 Y = 0 := by
  simp only [mapZ, Matrix.zero_apply, zero_smul, Finset.sum_const_zero]

theorem mapZ_sum (σ : X → X → ℝ) {s : ℕ} (q : Fin s → X) {ι : Type*} (t : Finset ι)
    (Z : ι → Matrix (Fin s) (Fin s) ℂ) (Y : WeylAlg X) :
    mapZ σ q (∑ a ∈ t, Z a) Y = ∑ a ∈ t, mapZ σ q (Z a) Y := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, mapZ_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mapZ_add, ih]

theorem mapZ_one (σ : X → X → ℝ) {s : ℕ} (q : Fin s → X) (Y : WeylAlg X) :
    mapZ σ q (1 : Matrix (Fin s) (Fin s) ℂ) Y = ∑ j, wmul σ (wmul σ (W (q j)) Y) (W (-q j)) := by
  unfold mapZ
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq]
  simp

theorem mapZ_one_wone (σ : X → X → ℝ) (hσ : IsSymplectic σ) {s : ℕ} (q : Fin s → X) :
    mapZ σ q (1 : Matrix (Fin s) (Fin s) ℂ) wone = (s : ℂ) • wone := by
  rw [mapZ_one]
  simp only [conj_wone σ hσ, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ]


theorem norm_mul_norm_le_sum {s : ℕ} (x : Fin s → ℂ) (j k : Fin s) :
    ‖x j‖ * ‖x k‖ ≤ ∑ i, ‖x i‖ ^ 2 := by
  have hj : ‖x j‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2 :=
    Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ j)
  have hk : ‖x k‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2 :=
    Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ k)
  nlinarith [two_mul_le_add_sq (‖x j‖) (‖x k‖)]

theorem quad_norm_le {s : ℕ} (Z : Matrix (Fin s) (Fin s) ℂ) (x : Fin s → ℂ) :
    ‖star x ⬝ᵥ (Z *ᵥ x)‖ ≤ (∑ j, ∑ k, ‖Z j k‖) * ∑ i, ‖x i‖ ^ 2 := by
  have h1 : star x ⬝ᵥ (Z *ᵥ x) = ∑ j, ∑ k, star (x j) * (Z j k * x k) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [h1, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_mul, norm_star]
  have := norm_mul_norm_le_sum x j k
  have h0 : 0 ≤ ‖Z j k‖ := norm_nonneg _
  nlinarith [norm_nonneg (x j), norm_nonneg (x k)]

theorem psd_last {s : ℕ} (hs : 0 < s) (Zs : Matrix (Fin s) (Fin s) ℂ) (hZ : Zs.PosSemidef) :
    ((((1 / (s : ℝ)) : ℝ) : ℂ) • (1 : Matrix (Fin s) (Fin s) ℂ) -
      (((1 / ((s : ℝ) * (1 + ∑ j, ∑ k, ‖Zs j k‖))) : ℝ) : ℂ) • Zs).PosSemidef := by
  set S : ℝ := ∑ j, ∑ k, ‖Zs j k‖ with hS
  set μ : ℝ := 1 / ((s : ℝ) * (1 + S)) with hμ
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => norm_nonneg _
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hZ.1.eq]
    simp [Complex.conj_ofReal]
  · intro x
    have hq : 0 ≤ star x ⬝ᵥ (Zs *ᵥ x) := hZ.dotProduct_mulVec_nonneg x
    set q := star x ⬝ᵥ (Zs *ᵥ x) with hqdef
    set N : ℝ := ∑ i, ‖x i‖ ^ 2 with hN
    have hNx : star x ⬝ᵥ x = (N : ℂ) := by
      simp only [dotProduct, Pi.star_apply, hN, Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    have hqr : q = (q.re : ℂ) := by
      rw [Complex.nonneg_iff] at hq
      apply Complex.ext
      · simp
      · simp [← hq.2]
    have hqb : q.re ≤ S * N := by
      have h1 := quad_norm_le Zs x
      rw [← hqdef] at h1
      exact (Complex.re_le_norm q).trans h1
    have hexp : star x ⬝ᵥ (((((1 / (s : ℝ)) : ℝ) : ℂ) • (1 : Matrix (Fin s) (Fin s) ℂ) -
        ((μ : ℝ) : ℂ) • Zs) *ᵥ x) = (((1 / (s : ℝ)) * N - μ * q.re : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul, hNx, ← hqdef]
      conv_lhs => rw [hqr]
      simp only [smul_eq_mul]
      push_cast
      ring
    rw [hexp, Complex.zero_le_real]
    have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => by positivity
    have hμS : μ * S ≤ 1 / (s : ℝ) := by
      rw [hμ, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hsR]
      nlinarith
    have : μ * q.re ≤ μ * (S * N) := mul_le_mul_of_nonneg_left hqb hμ0.le
    nlinarith

end HeraldedAux

open HeraldedAux in
theorem solution {X : Type*} [AddCommGroup X] [Module ℝ X]
    (σ : X → X → ℝ) (hσ : IsSymplectic σ) (Q : Submodule ℝ X) {A : ℕ} (Ω : Fin A → WeylAlg X → WeylAlg X)
    (hΩ : IsWeylInstrument σ Q Ω) :
    ∃ (μ : ℝ) (Ωt : Fin (A + 1) → WeylAlg X → WeylAlg X),
      0 < μ ∧ μ ≤ 1 ∧ IsWeylInstrument σ Q Ωt ∧ IsDiagonal σ Q Ωt ∧
      ∀ ω : WeylAlg X →ₗ[ℂ] ℂ, IsWeylState σ ω →
        ω (Ωt (Fin.last A) wone) = ((1 - μ : ℝ) : ℂ) ∧
        ∀ (a : Fin A) (Y : WeylAlg X), ω (Ωt a.castSucc Y) = (μ : ℂ) * ω (Ω a Y) := by
  obtain ⟨R, ⟨hover, hnorm⟩, hΩR⟩ := hΩ
  have hnorm' : ∑ a, R.map σ a wone = wone := hnorm
  have hs : 0 < R.s := by
    rcases Nat.eq_zero_or_pos R.s with h | h
    · exfalso
      have hsum : (∑ a, R.map σ a wone) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [map_eq_mapZ]
        unfold mapZ
        have : IsEmpty (Fin R.s) := by rw [h]; infer_instance
        simp
      have hw : (wone : WeylAlg X) ≠ 0 := by
        unfold wone W
        exact Finsupp.single_ne_zero.mpr one_ne_zero
      exact hw (hnorm'.symm.trans hsum)
    · exact h
  set Zs : Matrix (Fin R.s) (Fin R.s) ℂ := ∑ a, R.Z a with hZs
  have hZpsd : Zs.PosSemidef :=
    Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero
      (fun a _ => R.Z_psd a)
  set S : ℝ := ∑ j, ∑ k, ‖Zs j k‖ with hS
  set μ : ℝ := 1 / ((R.s : ℝ) * (1 + S)) with hμ
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => norm_nonneg _
  have hsR : (0 : ℝ) < R.s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ R.s := by exact_mod_cast hs
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  have hμ1 : μ ≤ 1 := by
    rw [hμ, div_le_one (by positivity)]
    nlinarith
  set c : ℝ := 1 / (R.s : ℝ) with hc
  have hcs : (c : ℂ) * (R.s : ℂ) = 1 := by
    rw [hc]; push_cast; field_simp
  let Zl : Matrix (Fin R.s) (Fin R.s) ℂ := (c : ℂ) • 1 - (μ : ℂ) • Zs
  have hZl : Zl.PosSemidef := psd_last hs Zs hZpsd
  let Zf : Fin (A + 1) → Matrix (Fin R.s) (Fin R.s) ℂ :=
    fun a => Fin.lastCases (motive := fun _ => Matrix (Fin R.s) (Fin R.s) ℂ) Zl
      (fun i => (μ : ℂ) • R.Z i) a
  have hZf : ∀ a, (Zf a).PosSemidef := by
    intro a
    refine Fin.lastCases ?_ (fun i => ?_) a
    · simp only [Zf, Fin.lastCases_last]; exact hZl
    · simp only [Zf, Fin.lastCases_castSucc]
      exact (R.Z_psd i).smul (Complex.zero_le_real.mpr hμ0.le)
  let R' : WeylMatrixRep X (A + 1) :=
    { s := R.s, Q := R.Q, Q_inj := R.Q_inj, Z := Zf, Z_psd := hZf }
  have hsumZ : ∑ a, Zf a = (c : ℂ) • 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [Zf, Fin.lastCases_castSucc, Fin.lastCases_last]
    rw [← Finset.smul_sum]
    simp only [Zl]
    abel
  have hmapsum : ∀ Y, ∑ a, R'.map σ a Y = mapZ σ R.Q ((c : ℂ) • 1) Y := by
    intro Y
    rw [← hsumZ, mapZ_sum]
    rfl
  have hZsw : mapZ σ R.Q Zs wone = wone := by
    rw [hZs, mapZ_sum]
    exact hnorm'
  refine ⟨μ, R'.map σ, hμ0, hμ1, ⟨R', ⟨hover, ?_⟩, fun a => rfl⟩,
    ⟨R.s, fun _ => c, R.Q, fun _ => by positivity, ?_, hover, ?_⟩, ?_⟩
  · show ∑ a, R'.map σ a wone = wone
    rw [hmapsum, mapZ_smul, mapZ_one_wone σ hσ, smul_smul, hcs, one_smul]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc]
    field_simp
  · intro Y
    rw [hmapsum, mapZ_smul, mapZ_one, Finset.smul_sum]
  · intro ω hω
    constructor
    · have h1 : R'.map σ (Fin.last A) wone = mapZ σ R.Q Zl wone := by
        show mapZ σ R.Q (Zf (Fin.last A)) wone = _
        simp only [Zf, Fin.lastCases_last]
      rw [h1]
      simp only [Zl]
      rw [mapZ_sub, mapZ_smul, mapZ_smul, mapZ_one_wone σ hσ, hZsw, smul_smul, hcs, one_smul,
        map_sub, map_smul, hω.1, smul_eq_mul, mul_one]
      push_cast
      ring
    · intro a Y
      have h2 : R'.map σ a.castSucc Y = (μ : ℂ) • R.map σ a Y := by
        show mapZ σ R.Q (Zf a.castSucc) Y = _
        simp only [Zf, Fin.lastCases_castSucc]
        rw [mapZ_smul]
        rfl
      rw [h2, map_smul, smul_eq_mul, hΩR a]
