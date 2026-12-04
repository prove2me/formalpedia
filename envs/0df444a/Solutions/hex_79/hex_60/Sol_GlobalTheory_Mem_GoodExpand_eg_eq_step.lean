-- Prove2me | solution 1 for GlobalTheory.Mem.GoodExpand.eg_eq_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:27:58.5631+00:00
-- url     : https://prove2.me/submissions/2b7861df-b8c6-45b8-8632-10aab56846a3

import Mathlib
import Definitions.hex_c0.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteLevelAdelicSubset
import Definitions.hex_60.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EvalConvGroupAlg
import Definitions.hex_49.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightRegularRepUnitaryStronglyContinuous
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_e0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EgEqStep
import Theorems.hex_5c.hex_45.Thm_Formalism_L2_SG_Pf_rowDictEgWellDef_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.SG.RowDict Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting MeasureTheory
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.GoodExpand
namespace GlobalTheory.Mem.GoodExpand
theorem _root_.solution {D : D7} (X : HidaSetting D) {red : X.B.I.Gf → G0g D.nd} (hr : IsRedHom X red) :
    eg X = fun x => if x ∈ X.B.I.Kset then D.ntypes.e0.coeff (red x) / ((X.B.μf (X.B.I.Kg X.B.g)).toReal : ℂ) else 0 := by
  funext x
  unfold eg
  by_cases hx : x ∈ X.B.I.Kset
  · have hex : x ∈ X.B.I.Kset ∧ ∃ γ : G0g D.nd, GoodAt X x γ := ⟨hx, red x, hr.1 x hx⟩
    rw [dif_pos hex, if_pos hx,
      Formalism.L2.SG.Pf.rowDictEgWellDef_holds X x _ _ (Classical.choose_spec hex.2) (hr.1 x hx)]
  · rw [dif_neg (fun h => hx h.1), if_neg hx]
end GlobalTheory.Mem.GoodExpand
