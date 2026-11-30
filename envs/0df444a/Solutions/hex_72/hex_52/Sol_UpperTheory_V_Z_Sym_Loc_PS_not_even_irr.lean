-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PS.not_even_irr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:26:45.142052+00:00
-- url     : https://prove2.me/submissions/e7a0b4dc-d470-4cb3-82ef-d68cae6272dc

import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
import Definitions.hex_02.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_WCard
import Definitions.hex_22.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_QuadraticTorusFixedVerticesFinite
import Definitions.hex_ff.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsLatticeIffFixedPointQuadraticTorus
import Definitions.hex_3b.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_NotEvenIrr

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
variable [IsDomain O] [IsDiscreteValuationRing O] {Δ : K}
namespace UpperTheory.V.Z.Sym.Loc.PS
theorem _root_.solution (L : IsLoc O Δ) {π : O} (hπ : Irreducible π) : ¬ EvenVal O (algebraMap O K π) := by
  haveI := L.frac
  rintro ⟨u, s, -, h⟩
  have h1 : IsIntegral O (s ^ 2) := by
    have : s ^ 2 = algebraMap O K ((u⁻¹ : Oˣ) * π) := by
      rw [map_mul, h, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
    rw [this]; exact isIntegral_algebraMap
  obtain ⟨r, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (IsIntegral.of_pow two_pos h1)
  rw [← map_pow, ← map_mul] at h
  have h2 : π = (u * r) * r := by rw [IsFractionRing.injective O K h]; ring
  have hr : IsUnit r := (hπ.isUnit_or_isUnit h2).elim isUnit_of_mul_isUnit_right id
  exact hπ.not_isUnit (h2 ▸ (u.isUnit.mul hr).mul hr)
end UpperTheory.V.Z.Sym.Loc.PS
