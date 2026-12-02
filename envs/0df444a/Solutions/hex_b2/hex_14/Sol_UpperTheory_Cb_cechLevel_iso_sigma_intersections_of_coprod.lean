-- Prove2me | solution 1 for UpperTheory.Cb.cechLevel_iso_sigma_intersections_of_coprod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T16:45:29.586799+00:00
-- url     : https://prove2.me/submissions/f09df28f-f34a-484f-97f9-e41560a3ee42

import Mathlib
import Definitions.hex_bd.hex_b5.Def_Development_EtaleCohomology_EtaleSheaves_CechYoneda
import Definitions.hex_84.hex_ce.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_CechLevelIsoSigmaIntersectionsOfCoprod
import Theorems.hex_59.hex_d8.Thm_UpperTheory_Cb_RestrictionCovers_nat_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory.E.CechSigmaProof LateralTheory.E.CechSigma_xy1Pf_Lev UpperTheory.Cb.RestrictionCovers
namespace UpperTheory.Cb
theorem _root_.solution :
    LateralTheory.E.t_E3Cut.Coprod → LateralTheory.E.CechSigma_xy1Pf_Lev.SchemeLevel := by
  intro _ Y X g O ι V hV n
  have hW : ∀ (j : Fin (n + 1) → ι) x, x ∈ (⨅ k, V (j k)) ↔ ∀ k, x ∈ V (j k) :=
    fun j x => mem_iInf_fin (fun k => V (j k)) x
  have hW' : ∀ (j : Fin (n + 1) → ι) x, x ∈ g ⁻¹ᵁ (⨅ k, V (j k)) ↔ ∀ k, x ∈ g ⁻¹ᵁ V (j k) :=
    fun j x => mem_iInf_fin (fun k => V (j k)) (g x)
  exact ⟨(Arrow.isoMk (asIso (Limits.Sigma.desc (cmp (g ⁻¹ᵁ O) (fun j => g ⁻¹ᵁ V j)
    (fun j => pre_le g (hV j)) _ hW'))) (asIso (Limits.Sigma.desc (cmp O V hV _ hW)))
    (nat_sq g O V hV n hW hW')).symm⟩
end UpperTheory.Cb
