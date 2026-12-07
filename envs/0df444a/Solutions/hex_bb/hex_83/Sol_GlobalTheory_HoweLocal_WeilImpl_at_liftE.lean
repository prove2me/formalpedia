-- Prove2me | solution 1 for GlobalTheory.HoweLocal.WeilImpl.at_liftE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:50:07.079247+00:00
-- url     : https://prove2.me/submissions/3693e3d4-d79c-42b1-a86a-368c1690a4fe

import Mathlib
import Definitions.hex_29.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureUAt
import Definitions.hex_ff.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommOff
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_31.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerPreservesAdelicSchwartz
import Definitions.hex_ed.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocCoLocDarboux
import Definitions.hex_60.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftEMulEq
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HoweLocal
open scoped TensorProduct Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.HoweLocal GlobalTheory.HoweLocal.WeilImpl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.HoweLocal.WeilImpl
theorem _root_.solution (v : Pl F) (z : Fv F v ⊗[F] E) : At (evFin F v) (liftE (E := E) v z) := by
  intro u hu
  have h1 : GlobalTheory.LatVac.liftV v 1 • liftE (E := E) v z = liftE v z := by
    rw [GlobalTheory.HoweLocal.LocCoords.liftV_one_smul, GlobalTheory.HoweLocal.LocCoords.compFin_liftE]
  rw [← h1, smul_smul, mul_comm, GlobalTheory.HoweLocal.LocCoords.liftV_mul, hu, mul_zero, map_zero, zero_smul]
end GlobalTheory.HoweLocal.WeilImpl
