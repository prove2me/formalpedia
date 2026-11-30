-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PS.fix_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:23:25.102727+00:00
-- url     : https://prove2.me/submissions/b6561d32-f315-41c0-aed0-54dc7a9958c3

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
theorem _root_.solution {S : Set (Etau K τ)} {t : K} (ε : Oˣ) (h : IsFixP O τ t S) : IsFixP O τ (algebraMap O K ε * t) S := by
  refine ⟨h.fg, fun y => ?_, h.stab⟩
  rw [h.dual]
  refine forall₂_congr fun x _ => ?_
  have e : algebraMap O K ((ε⁻¹ : Oˣ) : O) * algebraMap O K (ε : O) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨(ε : O) * r, by rw [map_mul, hr]; ring⟩
  · rintro ⟨r, hr⟩
    refine ⟨((ε⁻¹ : Oˣ) : O) * r, ?_⟩
    rw [map_mul, hr]
    linear_combination (t * (x * star y).im) * e
end UpperTheory.V.Z.Sym.Loc.PS
