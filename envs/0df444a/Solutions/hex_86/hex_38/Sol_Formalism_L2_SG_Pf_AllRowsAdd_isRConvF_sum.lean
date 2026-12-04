-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsAdd.isRConvF_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:36:15.594113+00:00
-- url     : https://prove2.me/submissions/a68614c1-aef8-4e7e-8166-f103a6439613

import Mathlib
import Definitions.hex_b8.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtAlg
import Definitions.hex_c5.hex_74.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RhoSurjPf
import Definitions.hex_c5.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsTr
import Definitions.hex_79.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowsGoodRed
import Definitions.hex_bf.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRedKer
import Definitions.hex_51.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRMul
import Definitions.hex_60.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsAdd
import Theorems.hex_71.hex_00.Thm_Formalism_FourierDecayAlt_P_A5x8_inner_sum
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_94.hex_46.Thm_Formalism_L2_SG_Pf_AllRowsRMul_R_facts
import Theorems.hex_15.hex_cb.Thm_Formalism_L2_SG_Pf_AllRowsRMul_phi_bound
import Theorems.hex_0b.hex_2f.Thm_Formalism_RankGapBounds_WeightedMeanData_phi_bound
import Theorems.hex_03.hex_59.Thm_ReciprocityTheory_ChartRestriction_DS_USum_inner_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra MeasureTheory
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsAdd
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsGA
  Formalism.L2.SG.Pf.AllRowsFin Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsES Formalism.L2.SG.Pf.AllRowsTr
  Formalism.L2.SG.Pf.AllRowsEtAlg
variable {D : D7}
variable (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.AllRowsAdd
theorem _root_.solution {ι : Type} (F : Finset ι) (f : ι → X.B.I.Gf → ℂ)
    (T : ι → (X.B.I.L2 X.B.μf X.B.fund →L[ℂ] X.B.I.L2 X.B.μf X.B.fund))
    (h : ∀ i, X.B.I.IsRConvF X.B.μf X.B.fund X.B.R (f i) (T i)) :
    X.B.I.IsRConvF X.B.μf X.B.fund X.B.R (fun x => ∑ i ∈ F, f i x) (∑ i ∈ F, T i) := by
  obtain ⟨-, -, hmeas⟩ := Formalism.L2.SG.Pf.AllRowsRMul.R_facts X
  refine ⟨integrable_finsetSum _ fun i _ => (h i).1, fun x y => ?_⟩
  rw [ContinuousLinearMap.sum_apply, inner_sum]
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => (h i).1.mul_bdd ((hmeas x y).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun c => Formalism.L2.SG.Pf.AllRowsRMul.phi_bound X x y c)]
  exact Finset.sum_congr rfl fun i _ => (h i).2 x y
end Formalism.L2.SG.Pf.AllRowsAdd
