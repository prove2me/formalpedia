-- Prove2me | solution 2 for GlobalTheory.HoweLocal.liftU_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:42:06.184306+00:00
-- url     : https://prove2.me/submissions/0edf1b1d-8666-4d93-8733-c130d905056c

import Mathlib
import Definitions.hex_29.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureUAt
import Definitions.hex_ed.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocCoLocDarboux
import Definitions.hex_d5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftECompFinOfAt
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
open GlobalTheory GlobalTheory.HoweLocal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (v : Pl F) (z : (Fv F v ⊗[F] E)ˣ) :
    ((liftU v z : (AE F E)ˣ) : AE F E) = 1 + liftE v ((z : Fv F v ⊗[F] E) - 1) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
