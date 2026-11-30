-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Wt.glue_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:14:45.643123+00:00
-- url     : https://prove2.me/submissions/273f537e-ca31-4b14-adfc-ffc3bcc78c8e

import Definitions.hex_9d.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_ThFacts
import Definitions.hex_bb.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_CoeffScale
import Definitions.hex_f2.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_FinMH
import Definitions.hex_02.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_MemHomogeneousExponentsOneBlock
import Theorems.hex_32.hex_62.Thm_UpperTheory_V_Z_Sym_Wt_glue_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Wt
variable {K : Type} [Fintype K] {d : ℕ}
namespace UpperTheory.V.Z.Sym.Wt
theorem _root_.solution : Function.Injective (glue : (K → (Unit × Fin d →₀ ℕ)) → _) := by
  intro μ ν h
  funext k
  ext ⟨⟨⟩, i⟩
  have h' := congrArg (fun m => m (k, i)) h
  simpa [glue_apply] using h'
end UpperTheory.V.Z.Sym.Wt
