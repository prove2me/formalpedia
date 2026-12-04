-- Prove2me | solution 1 for GlobalTheory.InertSph.Invert.evT_mem_latV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:40:38.145485+00:00
-- url     : https://prove2.me/submissions/091706c5-c847-46e3-8ca2-e7fc4f7b3f05

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_49.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLocalFieldDataExists
import Definitions.hex_ff.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInversePreservingAdelicLatticeAtPlace
import Theorems.hex_68.hex_fc.Thm_GlobalTheory_InertSph_Invert_at_of_mem
import Theorems.hex_e7.hex_cc.Thm_GlobalTheory_InertSph_Invert_liftT_evT_of_at
import Theorems.hex_ab.hex_55.Thm_GlobalTheory_InertSph_Invert_mem_latV
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.InertSph GlobalTheory.InertSph.Invert
open GlobalTheory.InertLocField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.InertSph.Invert
theorem _root_.solution {d : ℕ} {W : Spc F E d} {v : Pl F} {z : Fin d → AE F E} (hz : z ∈ latAt W v) :
    (fun i => evT E v (z i)) ∈ latV W v := by
  rw [mem_latV]
  convert hz using 1
  funext i
  exact liftT_evT_of_at (at_of_mem hz i)
end GlobalTheory.InertSph.Invert
