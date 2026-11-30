-- Prove2me | solution 1 for Formalism.L2.SG.LsDatumA.psiTilde_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:16:22.683381+00:00
-- url     : https://prove2.me/submissions/3c54ac65-84f1-42ad-b7fa-dbbd11a97fd3

import Mathlib
import Definitions.hex_0f.hex_88.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MmIntOfGeneric
import Definitions.hex_3a.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HermitianW0SpanZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LsDatumA
open Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) {r : ℕ}
namespace Formalism.L2.SG.LsDatumA
theorem _root_.solution (t₁ t₂ : Term V M r) (ψ : ↥(H.W0 t₁.f t₁.f') ≃ₗ[E] ↥(H.W0 t₂.f t₂.f'))
    (hψ : ∀ x y, H.h (ψ x) (ψ y) = H.h x y) (N₁ N₂ : Submodule M.L.O V)
    (hN₁ : N₁ ≤ (H.W0 t₁.f t₁.f').restrictScalars M.L.O) (hN₂ : N₂ ≤ (H.W0 t₂.f t₂.f').restrictScalars M.L.O)
    (hN : ∀ x : ↥(H.W0 t₁.f t₁.f'), (x : V) ∈ N₁ ↔ (ψ x : V) ∈ N₂) (x : ↥(ThSharp H t₁ N₁)) :
    psiTilde H t₁ t₂ ψ hψ N₁ N₂ hN₁ hN₂ hN (dwMk H t₁ N₁ x) =
      dwMk H t₂ N₂ (psiSharp H t₁ t₂ ψ hψ N₁ N₂ hN₁ hN₂ hN x) := rfl
end Formalism.L2.SG.LsDatumA
