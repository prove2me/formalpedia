-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.mem_ZK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:23:28.469251+00:00
-- url     : https://prove2.me/submissions/13483304-71d8-490a-870e-4b60f7b22225

import Definitions.hex_0f.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_FzkLaw
import Definitions.hex_17.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_ExistsOfGOrbNe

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
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {τ : K}
namespace UpperTheory.V.Z.Sym.Loc
theorem _root_.solution {g : GL (Fin 2) K} : g ∈ ZK O K ↔ ∃ (z : Kˣ) (k : GL (Fin 2) O),
    g = Matrix.GeneralLinearGroup.scalar (Fin 2) z * Matrix.GeneralLinearGroup.map (algebraMap O K) k := by
  haveI hN : ((Matrix.GeneralLinearGroup.scalar (Fin 2) : Kˣ →* GL (Fin 2) K).range).Normal := by
    rw [← Matrix.GeneralLinearGroup.center_eq_range_scalar]
    infer_instance
  rw [ZK, ← SetLike.mem_coe, Subgroup.normal_mul, KG]
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
    exact ⟨z, k, rfl⟩
  · rintro ⟨z, k, rfl⟩
    exact ⟨_, ⟨z, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
end UpperTheory.V.Z.Sym.Loc
