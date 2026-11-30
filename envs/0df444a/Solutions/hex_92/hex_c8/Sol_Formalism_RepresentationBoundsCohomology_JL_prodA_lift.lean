-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JL.prodA_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:28:30.178742+00:00
-- url     : https://prove2.me/submissions/f5362fb2-a41a-4034-9b7c-d3b8afd4d7a1

import Definitions.hex_9f.hex_34.Def_Formalism_WachLatticeTwists_SplitLocalLifts_Statement
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_d4.hex_49.Def_Formalism_WachLatticeTwists_SplitLocalLifts_SplitLocalLiftProofs_NatCastPowSmul
import Theorems.hex_47.hex_24.Thm_Formalism_RepresentationBoundsCohomology_N2_lifting_theorem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JL
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.JL
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {H₁ H₂ : Type} [AddCommGroup H₁] [Module ℤ_[ℓ] H₁]
    [AddCommGroup H₂] [Module ℤ_[ℓ] H₂] (Hf₁ : Submodule ℤ_[ℓ] H₁) (Hf₂ : Submodule ℤ_[ℓ] H₂)
    (g : H₁ →ₗ[ℤ_[ℓ]] H₂) (e : ℕ) (h : ProdA ℓ Hf₁ Hf₂ g e) : LiftZ ℓ Hf₁ Hf₂ g e := by
  obtain ⟨h2, A, _, _, B, M, u, H, jumps, c, D₀, D₁, D₂, _, _, _, _, _, _, _, _, _, _, _, _, W₀, W₁,
    W₂, S, δ, cl₁, cl₂, I, _, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
    a17, a18, a19, rfl⟩ := h
  exact lifting_theorem.2.1 ℓ h2 A B M u H jumps c a1 a2 a3 a4 a5 D₀ D₁ D₂ W₀ W₁ W₂ S δ H₁ H₂ cl₁ cl₂ Hf₁
    Hf₂ g I a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
end Formalism.RepresentationBoundsCohomology.JL
