-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.Kplug.FormalGroupLawNegation.LocRep.diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T12:51:09.704638+00:00
-- url     : https://prove2.me/submissions/7530fa18-b60e-49b4-ad4f-ad6bb95602fc

import Definitions.hex_96.hex_1a.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ResidueVanishing_Leaves
import Definitions.hex_90.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ResidueVanishing_LocalRepresentationSmoothness
import Theorems.hex_08.hex_2b.Thm_PositivityTheory_Rg_Rsw_Kplug_FormalGroupLawNegation_LocRep_eq
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Eis
open GlobalTheory.StdUnn PositivityTheory.Rg.Rsw
open Filter Topology Set Metric
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.Kplug PositivityTheory.Rg.Rsw.Kplug.FormalGroupLawNegation
variable {D : D7} (V : HSp D) (Φ : ℂ → GA D (dblSp V) → ℂ) (d : Polynomial ℂ)
variable {V Φ d}
namespace PositivityTheory.Rg.Rsw.Kplug.FormalGroupLawNegation
namespace LocRep
theorem _root_.solution {z : ℂ} (h : LocRep V Φ d z) (g : GA D (dblSp V)) : DifferentiableAt ℂ (Ek V Φ d · g) z := by
  obtain ⟨W, F, hW, hz, hd, -, e⟩ := h.eq
  exact ((hd g).differentiableAt (hW.mem_nhds hz)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hW.mem_nhds hz) fun u hu => e u hu g)
end LocRep
end PositivityTheory.Rg.Rsw.Kplug.FormalGroupLawNegation
