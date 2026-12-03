-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FormFamilies.exists_finset_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T03:47:28.130151+00:00
-- url     : https://prove2.me/submissions/8548d56f-9821-4acc-a1d7-b97e0ef4bce3

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_fb.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmallPointsCoordRatioBoundStatement
import Definitions.hex_74.hex_2a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MatchStatement
import Definitions.hex_de.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordRelationsHomogeneous
import Theorems.hex_1e.hex_07.Thm_GlobalTheory_CompanionTheory_Ar_FormFamilies_aeval_mul_homog
import Theorems.hex_6b.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_FormFamilies_exists_clear
import Theorems.hex_52.hex_a0.Thm_GlobalTheory_CompanionTheory_Ar_FormFamilies_vanish
import Theorems.hex_2c.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_FormFamilies_coe_aeval_ratioA
import Theorems.hex_ec.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_FormFamilies_span_top
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_d5.hex_07.Thm_P2M_GroundTheory_Heights__Heights_Inter_PFHoriz_exists_clear_d073348b32e3
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FormFamilies
open MvPolynomial
variable {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
  (y : (Σ k, J k) → Ω)
namespace GlobalTheory.CompanionTheory.Ar.FormFamilies
theorem _root_.solution [CharZero Ω] (k₀ : K) (hy : ∀ k, ∃ j, y ⟨k, j⟩ ≠ 0)
    (S : Set (MvPolynomial (J k₀) ℤ)) (hS : ∀ f ∈ S, ∃ n, f.IsHomogeneous n)
    (H : ∀ (L : Type) [Field L] [CharZero L] (z : (Σ k, J k) → L),
      z ∈ Small.ptsOver L (mCoordIdeal y) → ∃ f ∈ S, aeval (fun i => z ⟨k₀, i⟩) f ≠ 0)
    (i : J k₀) (hi : y ⟨k₀, i⟩ ≠ 0) :
    ∃ T : Finset (MvPolynomial (J k₀) ℤ), (T : Set _) ⊆ S ∧
      ∀ (L : Type) [Field L] [CharZero L] (z : (Σ k, J k) → L),
        z ∈ Small.ptsOver L (mCoordIdeal y) → z ⟨k₀, i⟩ ≠ 0 →
          ∃ f ∈ T, aeval (fun i => z ⟨k₀, i⟩) f ≠ 0 := by
  classical
  have htop := span_top y k₀ hy S H i hi
  obtain ⟨s, hs, hspan⟩ := (Ideal.span_eq_top_iff_finite _).1 htop
  obtain ⟨T, hT, rfl⟩ := Finset.subset_set_image_iff.1 hs
  refine ⟨T, hT, ?_⟩
  intro L _ _ z hz hzi
  by_contra hall
  push_neg at hall
  have key : ∀ b ∈ Ideal.span ((T.image fun f => aeval (ratioA y k₀ i) f :
      Finset (chartSub y k₀ i)) : Set (chartSub y k₀ i)),
      ∃ (N : ℕ) (G : MvPolynomial (J k₀) ℤ), N ≠ 0 ∧ (N : Ω) * (b : Ω) = aeval (ratio y k₀ i) G ∧
        aeval (fun j => z ⟨k₀, j⟩ / z ⟨k₀, i⟩) G = 0 := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
      obtain ⟨f, hf, rfl⟩ := hx
      refine ⟨1, f, one_ne_zero, by rw [Nat.cast_one, _root_.one_mul, coe_aeval_ratioA], ?_⟩
      obtain ⟨n, hn⟩ := hS f (hT hf)
      have h1 := aeval_mul_homog hn (z ⟨k₀, i⟩)⁻¹ (fun j => z ⟨k₀, j⟩)
      rw [hall f hf, mul_zero] at h1
      rw [← h1]
      congr 2
      funext j
      rw [div_eq_inv_mul]
    | zero => exact ⟨1, 0, one_ne_zero, by simp, by simp⟩
    | add x w _ _ hx hw =>
      obtain ⟨N1, A1, h1, e1, v1⟩ := hx
      obtain ⟨N2, A2, h2, e2, v2⟩ := hw
      refine ⟨N1 * N2, C (N2 : ℤ) * A1 + C (N1 : ℤ) * A2, mul_ne_zero h1 h2, ?_, ?_⟩
      · simp only [map_add, map_mul, aeval_C, eq_intCast, Int.cast_natCast, map_natCast, ← e1, ← e2,
          Nat.cast_mul, AddMemClass.coe_add]
        ring
      · simp only [map_add, map_mul, v1, v2, mul_zero, add_zero]
    | smul a x _ hx =>
      obtain ⟨N1, A1, h1, e1⟩ := exists_clear (ratio y k₀ i) a.2
      obtain ⟨N2, A2, h2, e2, v2⟩ := hx
      refine ⟨N1 * N2, A1 * A2, mul_ne_zero h1 h2, ?_, ?_⟩
      · simp only [map_mul, ← e1, ← e2, Nat.cast_mul, smul_eq_mul, MulMemClass.coe_mul]
        ring
      · simp only [map_mul, v2, mul_zero]
  obtain ⟨N, G, hN, e1, e2⟩ := key 1 (by rw [hspan]; trivial)
  have hG : aeval (ratio y k₀ i) (G - C (N : ℤ)) = 0 := by
    simp [← e1]
  have h1 := vanish y hz i hi hzi _ hG
  simp only [map_sub, e2, aeval_C, eq_intCast, zero_sub, neg_eq_zero, Int.cast_natCast, map_natCast] at h1
  exact hN (Nat.cast_eq_zero.mp h1)
end GlobalTheory.CompanionTheory.Ar.FormFamilies
