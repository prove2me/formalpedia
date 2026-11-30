-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PS.gen_ml
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:23:58.486125+00:00
-- url     : https://prove2.me/submissions/becc5486-9142-43b2-adb7-655fba6fb7c3

import Definitions.hex_4c.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_Fv
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PS
open QuadraticAlgebra
variable {O : Type} [CommRing O] {K : Type} [Field K] [Algebra O K] {τ : K}
namespace UpperTheory.V.Z.Sym.Loc.PS
theorem _root_.solution {S : Set (Etau K τ)} {y : (Etau K τ)ˣ} (h : Gen O τ S y) (z : (Etau K τ)ˣ) :
    Gen O τ (ml z S) (z * y) := by
  refine ⟨⟨_, h.1, (Units.val_mul z y).symm⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [mul_inv_rev, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
  exact h.2 x hx
end UpperTheory.V.Z.Sym.Loc.PS
