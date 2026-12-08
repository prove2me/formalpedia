-- Prove2me | solution 2 for GlobalTheory.ThK.SoPolSplit.finPart_glue
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:57:46.284502+00:00
-- url     : https://prove2.me/submissions/7f3c4a15-75a5-48ca-8503-491e8b7eefad

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ec.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedDataTensorDecomposition
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SoPolSplit
variable {F : Type} [Field F] [NumberField F]
theorem solution {κ : Type} (φ : ∀ v : Pl F, (κ → Fv F v) → ℂ) (a : κ → mixedEmbedding.mixedSpace F)
    (y : κ → AF F) : finPart φ (glue a y) = finPart φ y := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
