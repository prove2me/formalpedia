-- Prove2me | solution 1 for PositivityTheory.Xgn.A_bundle_ops.op_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:32:05.242689+00:00
-- url     : https://prove2.me/submissions/c2f2c370-6416-4ce9-a1c5-886f3788a3b3

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_76.hex_55.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SumMemLoc
import Definitions.hex_b2.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AffineHilbertIdealSheafOfQuotientIdealTop
import Definitions.hex_c8.hex_a8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XBundleOfFamily
import Definitions.hex_df.hex_00.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XBundleOps
import Theorems.hex_de.hex_76.Thm_PositivityTheory_Xgn_A_bundle_ops_locFree_prod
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
theorem _root_.solution (N N₁ : ℕ) (V : Type) [AddCommGroup V] [Module Ω V] (V₁ : Type) [AddCommGroup V₁]
    [Module Ω V₁] (E : ChartBundle O (mseg x) N V) (F : ChartBundle O (mseg x) N₁ V₁) :
    ∃ P : ChartBundle O (mseg x) (N + N₁) (V × V₁),
      ∀ s, mseg x s ≠ 0 → P.lat s = (E.lat s).prod (F.lat s) := by
  obtain ⟨hE, hE'⟩ := (PositivityTheory.Xgn.t_bundle_of_family O Ω K ι x N V).2 E
  obtain ⟨hF, hF'⟩ := (PositivityTheory.Xgn.t_bundle_of_family O Ω K ι x N₁ V₁).2 F
  refine (PositivityTheory.Xgn.t_bundle_of_family O Ω K ι x _ _).1 (fun s => (E.lat s).prod (F.lat s))
    ⟨fun s hs a ha v hv => ⟨hE.1 s hs a ha _ hv.1, hF.1 s hs a ha _ hv.2⟩,
      fun s t hs ht v hv => ?_⟩ fun s hs => locFree_prod _ _ _ (hE' s hs) (hF' s hs)
  obtain ⟨n, hn⟩ := hE.2 s t hs ht _ hv.1
  obtain ⟨m, hm⟩ := hF.2 s t hs ht _ hv.2
  refine ⟨n + m, ?_, ?_⟩
  · have := hE.1 t ht _ (pow_mem (div_mem x s t) m) _ hn
    rw [smul_smul, ← pow_add, add_comm] at this
    exact this
  · have := hF.1 t ht _ (pow_mem (div_mem x s t) n) _ hm
    rw [smul_smul, ← pow_add] at this
    exact this
end PositivityTheory.Xgn.A_bundle_ops
