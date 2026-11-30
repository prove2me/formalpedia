-- Prove2me | solution 1 for DualFramesAlt.FrameAbs.exists_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:47:27.067427+00:00
-- url     : https://prove2.me/submissions/e46c5bcb-8e22-4665-9730-68ca2c72dca1

import Mathlib
import Definitions.hex_db.hex_52.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaO
import Definitions.hex_aa.hex_be.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaJ
import Definitions.hex_88.hex_c4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaI
import Definitions.hex_bb.hex_3f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaB
import Definitions.hex_8e.hex_16.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrameAbs
import Theorems.hex_fc.hex_8c.Thm_DualFramesAlt_FrameAbs_MatIn_sub
import Theorems.hex_90.hex_33.Thm_DualFramesAlt_FrameAbs_map_sub_ring
import Theorems.hex_f0.hex_c3.Thm_DualFramesAlt_FrameAbs_frame_exists_of_eigenvalues
import Theorems.hex_92.hex_ea.Thm_DualFramesAlt_FrameAbs_frame_unique_of_eigenvalues

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.FrameAbs
open Matrix
variable {A : Type*} [CommRing A] {d : ℕ}
variable {O : Type*} [CommRing O] [Algebra O A] {σ : A →+* A} {Γ : Matrix (Fin d) (Fin d) A}
  {π : A} {ev : ℕ → A}
namespace DualFramesAlt.FrameAbs
theorem _root_.solution {O : Type*} [CommRing O] [Algebra O A] {σ : A →+* A}
    {Γ : Matrix (Fin d) (Fin d) A} {π : A} {ev : ℕ → A} (h : Hyp O σ Γ π ev) (M : ℕ) (hM : 1 ≤ M) :
    (∃ H, IsFrame σ Γ π (∏ y ∈ Finset.Ico 1 M, ev y) M H) ∧
    (∀ H H', IsFrame σ Γ π (∏ y ∈ Finset.Ico 1 M, ev y) M H →
      IsFrame σ Γ π (∏ y ∈ Finset.Ico 1 M, ev y) M H' → MatIn (Ideal.span {π ^ M}) (H - H')) := by
  refine ⟨frame_exists_of_eigenvalues h.hσ h.hΓ h.hσπ h.hσev M hM, fun H H' hH hH' => ?_⟩
  apply frame_unique_of_eigenvalues h.hσ h.hΓ h.hπ h.hσπ h.hnzd M hM
  · have := hH.1.sub hH'.1
    rwa [sub_sub_sub_cancel_right] at this
  · have e : Γ * (H - H').map σ - (H - H') = (Γ * H.map σ - H) - (Γ * H'.map σ - H') := by
      rw [map_sub_ring, Matrix.mul_sub]; abel
    rw [e]
    exact hH.2.sub hH'.2
end DualFramesAlt.FrameAbs
