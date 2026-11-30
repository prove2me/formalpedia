-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.CP.unimodular_image_smul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:44:59.752361+00:00
-- url     : https://prove2.me/submissions/acb6c048-e252-4867-b14c-4a152e4ac2b3

import Definitions.hex_39.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_IsUnimodularCliffordLatticeStabilizer
import Definitions.hex_52.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_LatticeHomothetyOfEqUnimodular

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.CP
open QuadraticAlgebra
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ τ : K}
  {c t s : K} {ε : Oˣ} {β : Etau K τ}
omit [IsDomain O] [IsDiscreteValuationRing O]
namespace UpperTheory.V.Z.Sym.Loc.CP
theorem _root_.solution (k : Kˣ) (Λ : Set (Etau K τ)) : S0 s β (((k : K) • ·) '' Λ) = S0 s β Λ := by
  ext v
  simp only [S0, Set.mem_setOf_eq]
  constructor
  · intro h y hy
    have := h ((k : K) • y) ⟨y, hy, rfl⟩
    rw [map_smul] at this
    obtain ⟨x, hx, hxy⟩ := this
    have : x = psi s β v y := smul_right_injective _ (Units.ne_zero k) hxy
    exact this ▸ hx
  · rintro h _ ⟨y, hy, rfl⟩
    rw [map_smul]
    exact ⟨_, h y hy, rfl⟩
end UpperTheory.V.Z.Sym.Loc.CP
