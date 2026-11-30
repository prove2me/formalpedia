-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PS.mem_ml
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:23:32.34713+00:00
-- url     : https://prove2.me/submissions/c58c574d-f155-49f9-82df-4988f705afa6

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
theorem _root_.solution {z : (Etau K τ)ˣ} {S : Set (Etau K τ)} {w : Etau K τ} :
    w ∈ ml z S ↔ ((z⁻¹ : (Etau K τ)ˣ) : Etau K τ) * w ∈ S := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [Units.inv_mul_cancel_left]
  · intro h
    exact ⟨_, h, Units.mul_inv_cancel_left z w⟩
end UpperTheory.V.Z.Sym.Loc.PS
