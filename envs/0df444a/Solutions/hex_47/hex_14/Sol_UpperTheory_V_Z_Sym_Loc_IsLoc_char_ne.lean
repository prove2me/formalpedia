-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.IsLoc.char_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:25:56.559319+00:00
-- url     : https://prove2.me/submissions/a51dad41-ad66-4def-b7c2-81717c28a316

import Definitions.hex_7a.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_SqrtO
import Definitions.hex_47.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_EvenOfNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
open IsLocalRing Polynomial QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ : K}
namespace UpperTheory.V.Z.Sym.Loc
namespace IsLoc
theorem _root_.solution (L : IsLoc O Δ) : ringChar (ResidueField O) ≠ 2 := by
  intro h
  have hu : IsUnit (2 : ResidueField O) := by
    have h2 := L.two.map (residue O)
    rwa [map_ofNat] at h2
  have h2 : ((ringChar (ResidueField O) : ℕ) : ResidueField O) = 0 := ringChar.Nat.cast_ringChar
  rw [h] at h2
  exact hu.ne_zero (by exact_mod_cast h2)
end IsLoc
end UpperTheory.V.Z.Sym.Loc
