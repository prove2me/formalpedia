-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.NormCutK.reference_repr_mem_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:00:37.969248+00:00
-- url     : https://prove2.me/submissions/d384af79-490e-4f8d-9e47-8e96b2c47fd9

import Mathlib
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN
import Definitions.hex_46.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_ReferenceReprMemLattice
import Theorems.hex_bd.hex_28.Thm_PI_UnitaryDimensionFormula_NormCutK_frame_Lf
import Theorems.hex_25.hex_71.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_hA_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting PI.UnitaryDimensionFormula.unitaryCongruence Matrix
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.NormCutK
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace PI.UnitaryDimensionFormula.NormCutK
theorem _root_.solution {v : VA X.B.I} (hv : v ∈ X.B.I.Lf) : repr0 X v ∈ X.B.I.Lf := by
  obtain ⟨he, hf, hz, hb, hbd⟩ := frame_Lf X
  have sm : ∀ {u w : VA X.B.I}, u ∈ X.B.I.Lf → w ∈ X.B.I.Lf → hA X.B.I u v • w ∈ X.B.I.Lf :=
    fun {u w} hu hw =>
      (Submodule.smul_mem X.B.I.Lf (⟨hA X.B.I u v, hA_int X.B.I hu hv⟩ : IntAf X.B.I.F X.B.I.E) hw : _)
  unfold repr0
  refine add_mem (add_mem (sub_mem (add_mem ?_ ?_) ?_) ?_) ?_
  · exact Submodule.sum_mem _ fun a _ => sm (hf a) (he a)
  · exact Submodule.sum_mem _ fun a _ => sm (he a) (hf a)
  · exact sm hz hz
  · exact Submodule.sum_mem _ fun l _ => sm (hbd l) (hb l)
  · exact Submodule.sum_mem _ fun l _ => sm (hb l) (hbd l)
end PI.UnitaryDimensionFormula.NormCutK
