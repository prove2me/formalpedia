-- Prove2me | solution 1 for GroundTheory.ProfCoh.coindPairing_cupCochain_comp_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:59:04.157388+00:00
-- url     : https://prove2.me/submissions/8df40cf7-b27e-4ad8-808e-6eeb53fc228a

import Mathlib
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_dd.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConjHomotopyFunCupCochainZeroRight
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
import Theorems.hex_34.hex_60.Thm_GroundTheory_ProfCoh_coindPairing_cupCochain_apply
import Theorems.hex_27.hex_f9.Thm_GroundTheory_ProfCoh_cupCochain_comp_monoidHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory TensorProduct GroundTheory.GroupCoh
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable (V : Subgroup G) {N₁ N₂ N₃ : Rep.{u} k V} (μ : N₁ ⊗ N₂ ⟶ N₃)
namespace GroundTheory.ProfCoh
theorem _root_.solution (ι : H →* G) (x : G) {r s n : ℕ} (h : r + s = n)
    (F : (Fin r → G) → Rep.coind V.subtype N₁) (E : (Fin s → G) → Rep.coind V.subtype N₂)
    (σ : Fin n → mackeySubgroup V ι x) :
    ((coindPairing V μ).hom (cupCochain h F E (⇑ι ∘ ⇑(mackeySubgroup V ι x).subtype ∘ σ))).1 x =
      ((Rep.resFunctor (mackeyConj V ι x)).map μ).hom
        (cupCochain (G := mackeySubgroup V ι x) (A := Rep.res (mackeyConj V ι x) N₁)
          (B := Rep.res (mackeyConj V ι x) N₂) h
          (fun τ => (F (⇑ι ∘ ⇑(mackeySubgroup V ι x).subtype ∘ τ)).1 x)
          (fun τ => (E (⇑ι ∘ ⇑(mackeySubgroup V ι x).subtype ∘ τ)).1 x) σ) := by
  rw [cupCochain_comp_monoidHom]
  exact coindPairing_cupCochain_apply V μ ι x h (fun τ => F (⇑ι ∘ τ)) (fun τ => E (⇑ι ∘ τ)) σ
end GroundTheory.ProfCoh
