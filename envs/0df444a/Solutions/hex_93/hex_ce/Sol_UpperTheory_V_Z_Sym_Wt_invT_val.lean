-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Wt.invT_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:36:31.83811+00:00
-- url     : https://prove2.me/submissions/d7c2843e-b066-4292-bb9a-a97c67cb4d11

import Mathlib
import Definitions.hex_6c.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_RepGApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField
open scoped Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Wt
namespace UpperTheory.V.Z.Sym.Wt
theorem _root_.solution {R : Type} [CommRing R] {d : ℕ} (g : GL (Fin d) R) :
    (invT R d g : Matrix (Fin d) (Fin d) R) = ((g⁻¹ : GL (Fin d) R) : Matrix (Fin d) (Fin d) R)ᵀ := rfl
end UpperTheory.V.Z.Sym.Wt
