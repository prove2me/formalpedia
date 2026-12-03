-- Prove2me | solution 1 for CoverDenseAlt.CoverDense.exists_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T23:20:40.669884+00:00
-- url     : https://prove2.me/submissions/af0a8cef-7070-4dab-8b58-8acc6fb54da0

import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_43.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProject
import Definitions.hex_ab.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroForallComplexPointExtend
import Definitions.hex_ff.hex_e8.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_ExistsPointsOverNumberFields
import Theorems.hex_b1.hex_f5.Thm_CoverDenseAlt_CoverDense_exists_eval
import Theorems.hex_a9.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_Ht_JoinFacts_aeval_eq_zero_of_mem
import Theorems.hex_95.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_LocVal_homog_coordProd
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_3b.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_ChartLatSection_aeval_eq_zero_of_mem_a3afea90a62b
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_83.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFormsGeneric_aeval_scale_ce8ed09d11e6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open CoverDenseAlt CoverDenseAlt.CoverDense
open GlobalTheory.CompanionTheory.Ar.LocVal (homog_mul homog_coordProd aeval_scale)
open GlobalTheory.CompanionTheory.Ar.Ht.JoinFacts
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace CoverDenseAlt.CoverDense
theorem _root_.solution {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k} (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (hy : Birational y)
    (q : affRing y c) (hq : q ≠ 0) :
    ∃ F : MRing ι, (∃ a, IsMultiHomog F a) ∧ F ∉ mCoordIdeal y ∧ ∀ (L : Type) [Field L],
      ∀ w ∈ ptsOver L (mCoordIdeal y), aeval w F ≠ 0 → (∀ k, w ⟨k, c k⟩ ≠ 0) ∧
        ∃ φ : affRing y c →+* L, φ q ≠ 0 ∧ ∀ p, φ (affEl y c p) = w p / w ⟨p.1, c p.1⟩ := by
  obtain ⟨d, g, h, hg, hh, hn, he⟩ := hy (q : Ω)
  have hq' : (q : Ω) ≠ 0 := fun h0 => hq (Subtype.ext h0)
  have key : ∀ {T : Type} [Field T] (x : (Σ k, ι k) → T),
      aeval x (g * h * ∏ k, (X ⟨k, c k⟩ : MRing ι) ^ (1 : K → ℕ) k) = aeval x g * aeval x h * ∏ k, x ⟨k, c k⟩ := by
    intro T _ x
    rw [map_mul, map_mul, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Pi.one_apply, pow_one, aeval_X]
  refine ⟨g * h * ∏ k, (X ⟨k, c k⟩ : MRing ι) ^ (1 : K → ℕ) k,
    ⟨_, homog_mul (homog_mul hg hh) (homog_coordProd c 1)⟩, fun hmem => ?_, fun L _ w hw hwF => ?_⟩
  · have h0 := aeval_eq_zero_of_mem hmem
    rw [key, he] at h0
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hq' hn) hn) (Finset.prod_ne_zero_iff.mpr fun k _ => hc k) h0
  · rw [key] at hwF
    have hwg : aeval w g ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hwF)
    have hwh : aeval w h ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hwF)
    have hwc : ∀ k, w ⟨k, c k⟩ ≠ 0 := fun k =>
      Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hwF) k (Finset.mem_univ k)
    obtain ⟨φ, h1, h2⟩ := exists_eval (c := c) hw hwc
    refine ⟨hwc, φ, ?_, h1⟩
    rw [h2 q (aeval w g / aeval w h) ⟨d, g, h, hg, hh, hwh, he, (div_mul_cancel₀ _ hwh).symm⟩]
    exact div_ne_zero hwg hwh
end CoverDenseAlt.CoverDense
