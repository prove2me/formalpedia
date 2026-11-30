-- Prove2me | solution 1 for GlobalTheory.SUtoU.famU_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:17:02.12735+00:00
-- url     : https://prove2.me/submissions/59884acb-7281-4c9f-ad1a-d1e35e5f8096

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_f7.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmulOneMem
import Definitions.hex_2a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraParameterDescentStatement
import Definitions.hex_4e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtensionPreservesPropertiesStatement
import Definitions.hex_52.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestTypeParameterAscentStatement
import Definitions.hex_b8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocalStatement
import Definitions.hex_1a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtensionStatement
import Definitions.hex_41.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassificationOfSpecialUnitary
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_SUtoU_exists_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SUtoU
variable {n : ℕ}
namespace GlobalTheory.SUtoU
theorem _root_.solution (hn : 1 ≤ n) (ε : Fin n → Bool) (F : Fam n) (hF : ParamS ε F) (lam : Fin n → ℝ)
    (hlam : IsParU lam) : ExtProp ε F lam ((famU ε F).π lam) :=
  Classical.epsilon_spec (exists_ext hn ε F hF lam hlam)
end GlobalTheory.SUtoU
