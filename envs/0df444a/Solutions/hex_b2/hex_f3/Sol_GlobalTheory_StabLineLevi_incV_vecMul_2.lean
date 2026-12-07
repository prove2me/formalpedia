-- Prove2me | solution 2 for GlobalTheory.StabLineLevi.incV_vecMul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:34:25.774422+00:00
-- url     : https://prove2.me/submissions/1797d553-1456-4e73-9552-c6c6e11c01dc

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_c6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviTorusElementCm
import Definitions.hex_a4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualGram
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLevi
import Definitions.hex_fc.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicLeviUnipotentSplit
import Theorems.hex_ba.hex_72.Thm_GlobalTheory_PlaneProj_incV_vecMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.StabLineLevi
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem _root_.solution {m n : ℕ} (a : Fin m → E) (M : Matrix (Fin m) (Fin n) E) :
    incV F a ᵥ* incM F M = incV F (a ᵥ* M) := by
  first
  | exact (GlobalTheory.PlaneProj.incV_vecMul a M)
  | (intros; exact (GlobalTheory.PlaneProj.incV_vecMul a M))
  | (apply GlobalTheory.PlaneProj.incV_vecMul <;> first | assumption | infer_instance)
