-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.CP.mem_S0_of_sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:29:39.955139+00:00
-- url     : https://prove2.me/submissions/06a2511f-3572-470b-bee8-5fdd5997670e

import Definitions.hex_e3.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_ExistsPsi
import Definitions.hex_39.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_IsUnimodularCliffordLatticeStabilizer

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
omit [IsDomain O] [IsDiscreteValuationRing O]
namespace UpperTheory.V.Z.Sym.Loc.CP
theorem _root_.solution {s : K} {β y₁ y₂ : Etau K τ} {Λ : Set (Etau K τ)} (h : ∀ b, b ∈ Λ ↔ ∃ p q : O, b = algebraMap O K p • y₁ + algebraMap O K q • y₂)
    {v : K × Etau K τ} : v ∈ S0 s β Λ ↔ psi s β v y₁ ∈ Λ ∧ psi s β v y₂ ∈ Λ := by
  simp only [S0, Set.mem_setOf_eq]
  constructor
  · intro hv
    exact ⟨hv _ ((h _).2 ⟨1, 0, by simp⟩), hv _ ((h _).2 ⟨0, 1, by simp⟩)⟩
  · rintro ⟨h1, h2⟩ y hy
    obtain ⟨p, q, rfl⟩ := (h _).1 hy
    obtain ⟨p1, q1, e1⟩ := (h _).1 h1
    obtain ⟨p2, q2, e2⟩ := (h _).1 h2
    refine (h _).2 ⟨p * p1 + q * p2, p * q1 + q * q2, ?_⟩
    rw [map_add, map_smul, map_smul, e1, e2]
    simp only [map_add, map_mul, smul_add, smul_smul, add_smul]
    abel
end UpperTheory.V.Z.Sym.Loc.CP
