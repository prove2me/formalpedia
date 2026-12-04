-- Prove2me | solution 1 for GlobalTheory.DiffSOne.not_dvd_differentIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:29:54.968458+00:00
-- url     : https://prove2.me/submissions/8e0dacf3-eeb6-4386-a1c6-4df79ce1d15d

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_41.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_d7.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NotDvdDiff
import Definitions.hex_e3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LargePlaceNotDvdDifferent
import Theorems.hex_66.hex_84.Thm_GlobalTheory_DiffSOne_not_dvd_diff_of_split
import Theorems.hex_9a.hex_00.Thm_Formalism_L2_SG_Pf_FibD_not_dvd_diff
import Theorems.hex_6e.hex_a6.Thm_GlobalTheory_ChiGrid_S1_mem_OmF
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField
open GlobalTheory.ChiGrid GlobalTheory.SqTop
open GlobalTheory GlobalTheory.DiffSOne
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.DiffSOne
theorem _root_.solution : ∀ {D : D7} (large₂ : SizeData₂ D), Rec large₂ → ∀ v : HeightOneSpectrum (𝓞 D.host.F), v ∈ S1 D →
    ¬ v.asIdeal ∣ differentIdeal ℤ (𝓞 D.host.F) := by
  intro D large₂ hR v hv
  obtain ⟨⟨Pm, -, -⟩, -⟩ := hR.size
  rcases (S1_mem_OmF D).1 hv with h | h | h | h
  · exact Formalism.L2.SG.Pf.FibD.not_dvd_diff v 0 h
  · exact Formalism.L2.SG.Pf.FibD.not_dvd_diff v 1 h
  · exact not_dvd_diff_of_split D.host.F D.host.E D.host.pde_prime Pm.pde_split.1 v h
  · exact not_dvd_diff_of_split D.host.F D.host.E D.host.pde'_prime Pm.pde_split.2 v h
end GlobalTheory.DiffSOne
