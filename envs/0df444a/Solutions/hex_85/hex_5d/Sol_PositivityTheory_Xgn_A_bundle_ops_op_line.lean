-- Prove2me | solution 1 for PositivityTheory.Xgn.A_bundle_ops.op_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:46:21.845146+00:00
-- url     : https://prove2.me/submissions/bc935fbf-89aa-40a7-bb9a-10c00593fdac

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_76.hex_55.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SumMemLoc
import Definitions.hex_b2.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AffineHilbertIdealSheafOfQuotientIdealTop
import Definitions.hex_c8.hex_a8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XBundleOfFamily
import Definitions.hex_df.hex_00.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XBundleOps
import Theorems.hex_61.hex_8a.Thm_PositivityTheory_Xgn_A_bundle_ops_locFree_of_free
import Theorems.hex_97.hex_29.Thm_PositivityTheory_Xgn_A_bundle_ops_chart_le_loc
import Theorems.hex_4a.hex_ad.Thm_PositivityTheory_Xgn_A_bundle_ops_mon_mem
import Theorems.hex_51.hex_ea.Thm_PositivityTheory_Xgn_A_bundle_ops_mon_ne
import Theorems.hex_7c.hex_fc.Thm_PositivityTheory_Xgn_t_bundle_of_family


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_bundle_ops
variable (O : Type) [CommRing O] (Ω : Type) [Field Ω] [Algebra O Ω] (K : Type) [Fintype K]
  [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (x : (Σ k, ι k) → Ω)
namespace PositivityTheory.Xgn.A_bundle_ops
theorem _root_.solution (u : Ω) (a : K → ℤ) (hu : u ≠ 0) :
    ∃ A : ChartBundle O (mseg x) 1 Ω, IsLine O x u a A.lat := by
  let Γ : (∀ k, ι k) → AddSubgroup Ω := fun s =>
    (chartRing O (mseg x) s).toSubring.toAddSubgroup.map (AddMonoidHom.mulRight (u * chartMon x s a))
  have hΓ : ∀ s v, v ∈ Γ s ↔ ∃ r ∈ chartRing O (mseg x) s, v = r * (u * chartMon x s a) :=
    fun s v => ⟨fun ⟨r, hr, h⟩ => ⟨r, hr, h.symm⟩, fun ⟨r, hr, h⟩ => ⟨r, hr, h.symm⟩⟩
  have hL : ∀ s, mseg x s ≠ 0 → LocFree (chartRing O (mseg x) s) 1 (Γ s) := fun s hs => by
    have h0 : u * chartMon x s a ≠ 0 := mul_ne_zero hu (mon_ne x s hs a)
    refine locFree_of_free _ _ (fun _ => u * chartMon x s a) (linearIndependent_unique_iff.2 h0) ?_
      fun v => ?_
    · rw [eq_top_iff]
      intro v _
      exact (Submodule.mem_span_range_iff_exists_fun Ω).2
        ⟨fun _ => v / (u * chartMon x s a), by simp [div_mul_cancel₀ _ h0]⟩
    · rw [hΓ]
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact ⟨fun _ => r, fun _ => hr, by simp⟩
      · rintro ⟨r, hr, rfl⟩
        exact ⟨r 0, hr 0, by simp⟩
  obtain ⟨A, h⟩ := (PositivityTheory.Xgn.t_bundle_of_family O Ω K ι x 1 Ω).1 Γ
    ⟨fun s hs => (hL s hs).1, fun s t hs ht v hv => by
      obtain ⟨r, hr, rfl⟩ := (hΓ s v).1 hv
      obtain ⟨m, hm⟩ := mul_mem (chart_le_loc x s t hs hr) (mon_mem (O := O) x s t hs ht a)
      refine ⟨m, (hΓ _ _).2 ⟨_, hm, ?_⟩⟩
      have := mon_ne x t ht a
      rw [smul_eq_mul]
      generalize (mseg x s / mseg x t) ^ m = g
      field_simp⟩ hL
  exact ⟨A, fun s hs v => by rw [h s hs, hΓ]⟩
end PositivityTheory.Xgn.A_bundle_ops
