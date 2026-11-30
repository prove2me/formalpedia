-- Prove2me | solution 1 for CoverDenseAlt.exists_points_bounded_line_heights
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:13:02.190759+00:00
-- url     : https://prove2.me/submissions/2a1c199d-f784-40f7-8a75-cea7f1d7eaa5

import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_89.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveIsOrbit
import Definitions.hex_db.hex_2e.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_ExistsPointsBoundedLineHeights
import Theorems.hex_6c.hex_46.Thm_CoverDenseAlt_Dense0_aeval_back_eq_zero_iff
import Theorems.hex_0f.hex_89.Thm_CoverDenseAlt_Dense0_height_eq
import Theorems.hex_16.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_DenseBoundedHeight_main_ceffa8c3cb8a
import Theorems.hex_d5.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_FlagDegreeBound_main_c285503dc839
import Theorems.hex_3f.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HeightComparison_main_8fc8dea37d05
import Theorems.hex_37.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HeightLocalAgreement_main_14aba6ee240a
import Theorems.hex_e8.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_HeightLowerBound_main_c866561b889f
import Theorems.hex_fe.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HeightMetricChange_main_30d437697d28
import Theorems.hex_5d.hex_93.Thm_P2M_GroundTheory_Heights__Heights_HeightPullback_main_476a90b751d6
import Theorems.hex_63.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_SlopeMaxExtension_main_237ef5e070df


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
open CoverDenseAlt.Dense0 GroundTheory.Heights₂.Heights
namespace CoverDenseAlt
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (d : ℕ), IsArithVar P d → ∀ (J : Type) [Fintype J] (A : J → ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι), (∀ j, IsSmoothHerm (A j)) → ∃ C : ℝ, ∀ f : MRing ι, (∃ a, IsMultiHomog f a) → f ∉ P → ∃ (L : Type) (_ : Field L) (_ : NumberField L), ∃ w ∈ ptsOver L P, aeval w f ≠ 0 ∧ ∀ j, |lineHt (A j) L w| ≤ C := by
  intro K _ ι _ P d hP J _ A hA
  classical
  have hcard : ∀ k, Fintype.card (ι k) = (Fintype.card (ι k) - 1) + 1 := fun k => by
    obtain ⟨i, -⟩ := hP.2.1.2.2 k
    have : 0 < Fintype.card (ι k) := Fintype.card_pos_iff.mpr ⟨i⟩
    omega
  let n : K → ℕ := fun k => Fintype.card (ι k) - 1
  let e : ∀ k, ι k ≃ Fin (n k + 1) := fun k => Fintype.equivFinOfCardEq (hcard k)
  obtain ⟨S, C₀, hS, hdense, hC₀⟩ := DenseBoundedHeight.main K n (var e hP)
  choose m C hC using fun j => HeightComparison.main K n (var e hP) (line e (A j) (hA j))
  refine ⟨∑ j, |m j * C₀ + C j|, ?_⟩
  rintro f ⟨a, ha⟩ hf
  have hex : ∃ x ∈ S, evalCone x (φ e f) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hf ((mem_map_iff e P _).mp
      (hdense a (φ e f) ((geoMultiHomog_iff _ _).mp (homog_rename e ha)) hcon))
  obtain ⟨x, hxS, hx⟩ := hex
  have hxP := hS hxS
  have hval := aeval_back_eq_zero_iff e (algebraMap (coordField x) (AlgebraicClosure ℚ)) (coordVec x)
  refine ⟨coordField x, inferInstance, inferInstance, back e (coordVec x), ⟨fun k => ?_, fun g hg => ?_⟩, ?_,
    fun j => ?_⟩
  · obtain ⟨i, hi⟩ := back_nonzero e hxP.1 k
    exact ⟨i, fun h => hi (congrArg Subtype.val h)⟩
  · exact (hval g).mpr (hxP.2 _ (Ideal.mem_map_of_mem _ hg))
  · exact fun h => hx ((hval f).mp h)
  · rw [height_eq e (A j) (hA j)]
    have h1 := hC j x hxP
    have h2 : (m j : ℝ) * height (HermLine.standard n) x ≤ m j * C₀ :=
      mul_le_mul_of_nonneg_left (hC₀ x hxS) (Nat.cast_nonneg _)
    have h3 : |m j * C₀ + C j| ≤ ∑ j, |m j * C₀ + C j| :=
      Finset.single_le_sum (f := fun j => |m j * C₀ + C j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h4 := le_abs_self (m j * C₀ + C j)
    linarith
end CoverDenseAlt
