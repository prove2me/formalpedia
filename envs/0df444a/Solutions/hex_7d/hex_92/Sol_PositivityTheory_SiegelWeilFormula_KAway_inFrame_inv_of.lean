-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KAway.inFrame_inv_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:26:27.925126+00:00
-- url     : https://prove2.me/submissions/5b5dcb95-7bcb-492b-90ba-fe442f1dda51

import Definitions.hex_dd.hex_1a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_IsUnitDetInFrame
import Definitions.hex_25.hex_f2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_Imports
import Definitions.hex_68.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_SigmaSigma
import Definitions.hex_1a.hex_33.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_InFrameInvOf
import Theorems.hex_e5.hex_4d.Thm_PositivityTheory_SiegelWeilFormula_KAway_inFrame_mul
import Theorems.hex_41.hex_f6.Thm_PositivityTheory_SiegelWeilFormula_KAway_inFrame_one
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KAway
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.KAway
theorem _root_.solution (d : PositivityTheory.SiegelWeilFormula.SD σ) (x : d.G) (N : Matrix (Fin d.n ⊕ Fin d.n) (Fin d.n ⊕ Fin d.n) (AE F E))
    (h : inFrame d.b x * N = 1) : inFrame d.b x⁻¹ = N := by
  calc inFrame d.b x⁻¹ = inFrame d.b x⁻¹ * (inFrame d.b x * N) := by rw [h, Matrix.mul_one]
    _ = N := by rw [← Matrix.mul_assoc, ← inFrame_mul, inv_mul_cancel, inFrame_one, Matrix.one_mul]
end PositivityTheory.SiegelWeilFormula.KAway
