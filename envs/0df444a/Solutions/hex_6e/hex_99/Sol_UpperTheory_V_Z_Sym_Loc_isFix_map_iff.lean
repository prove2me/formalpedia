-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.isFix_map_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:25:45.078276+00:00
-- url     : https://prove2.me/submissions/ba50a9c0-6d39-43b6-a213-f41d2be053d4

import Definitions.hex_ad.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_WTrans
import Definitions.hex_90.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IsFixMapIff
import Theorems.hex_38.hex_30.Thm_UpperTheory_V_Z_Sym_Loc_isFix_map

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
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {Δ τ : K}
namespace UpperTheory.V.Z.Sym.Loc
theorem _root_.solution {c : K} {d m d' m' : EL Δ τ} (ψ : Sp Δ τ ≃ₗ[O] Sp Δ τ) (h1 : ∀ x y, herm c m (ψ x) (ψ y) = herm c m' x y)
    (h2 : ∀ x, semi d (ψ x) = ψ (semi d' x)) (S : Set (Sp Δ τ)) : IsFix O c d m (ψ '' S) ↔ IsFix O c d' m' S := by
  refine ⟨fun h => ?_, isFix_map ψ h1 h2⟩
  have := isFix_map (d := d') (m := m') ψ.symm (fun x y => by rw [← h1]; simp) (fun x => ψ.injective (by rw [← h2]; simp)) h
  rwa [← Set.image_comp, show (ψ.symm ∘ ψ : Sp Δ τ → Sp Δ τ) = id from funext ψ.symm_apply_apply, Set.image_id] at this
end UpperTheory.V.Z.Sym.Loc
