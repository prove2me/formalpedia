-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.EvenVal.of_mul_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:28:36.41417+00:00
-- url     : https://prove2.me/submissions/146df3d2-9ee4-4690-b6d1-357ec0615632

import Definitions.hex_73.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_DatIso
import Definitions.hex_db.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_H90
import Definitions.hex_f8.hex_7d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_DatSmul
import Definitions.hex_35.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LcountNorm
import Definitions.hex_39.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_ExistsUnitOneAddGenerator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ τ : K}
omit [IsDomain O] [IsDiscreteValuationRing O]
namespace UpperTheory.V.Z.Sym.Loc
namespace EvenVal
theorem _root_.solution {c : K} {u : O} (hu : IsUnit u) (h : EvenVal O (c * algebraMap O K u)) : EvenVal O c := by
  obtain ⟨v, rfl⟩ := hu
  obtain ⟨w, s, hs, he⟩ := h
  refine ⟨w * v⁻¹, s, hs, ?_⟩
  have hv : algebraMap O K (v : O) * algebraMap O K ((v⁻¹ : Oˣ) : O) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  calc c = c * algebraMap O K (v : O) * algebraMap O K ((v⁻¹ : Oˣ) : O) := by
        rw [mul_assoc, hv, mul_one]
    _ = _ := by
        rw [he, Units.val_mul, map_mul]
        ring
end EvenVal
end UpperTheory.V.Z.Sym.Loc
