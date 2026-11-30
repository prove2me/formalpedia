-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.CSize.compl_Mod_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:27:36.817896+00:00
-- url     : https://prove2.me/submissions/e1816410-62e1-4910-89d7-70a82fd2ed8c

import Definitions.hex_97.hex_a4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurableSetReg
import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
import Theorems.hex_aa.hex_a4.Thm_Formalism_MainNotions_LeviCoordinates_CSize_type_mass
import Theorems.hex_3f.hex_bb.Thm_Formalism_MainNotions_LeviCoordinates_CSize_compl_Mod_subset
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.LeviCoordinates.CSize
variable {X : CData} (S : CSize X)
namespace Formalism.MainNotions.LeviCoordinates.CSize
theorem _root_.solution (hS : S.Strata) (hD : S.Density) {C₁ : ℝ} (hts : cn_tauS X C₁ ≤ 1 / 2) (hn : 2 * X.qq + 1 ≤ X.I.n) :
    X.μ (S.Mod C₁)ᶜ ≤ ∑ J ∈ Finset.Icc 1 X.qq, ∑ c : Composition J, ENNReal.ofReal (X.I.vol X.μf X.fund * S.kap J c) := by
  refine le_trans (measure_mono (S.compl_Mod_subset hS hts)) ?_
  refine le_trans (measure_biUnion_finset_le _ _) (Finset.sum_le_sum fun J hJ => ?_)
  refine le_trans (measure_biUnion_finset_le _ _) (Finset.sum_le_sum fun c _ => ?_)
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hJ
  exact S.type_mass hD c h1 h2 (by omega)
end Formalism.MainNotions.LeviCoordinates.CSize
