-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Vertical_SecAlgFinite_proof_274e432fb2b0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T05:54:08.355411+00:00
-- url     : https://prove2.me/submissions/b469580a-98c2-4256-8839-ab643dab2d73

import Mathlib
import Definitions.hex_ec.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_StatementsChowNorm
import Definitions.hex_c8.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_PSecAlgFinite
import Theorems.hex_5b.hex_07.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecAlgFinite_coord_integral_86d2a8fe1e38

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Vertical
open MvPolynomial
noncomputable section
namespace GroundTheory.Heights₂.Heights.Vertical
namespace SecAlgFinite
theorem _root_.solution (h1 : IncidenceNull.Statement) : SecAlgFinite.Statement := by
  intro k E _ _ _ n e Q g y hy _ hg
  set Q' := Q.map (MvPolynomial.map (algebraMap k E))
  have htop : Algebra.adjoin E (Set.range (secCoord Q' y)) = ⊤ := by
    have h : Set.range (secCoord Q' y) = Ideal.Quotient.mkₐ E (secIdeal Q' y) '' Set.range X := by
      rw [← Set.range_comp]; rfl
    rw [h, ← AlgHom.map_adjoin, MvPolynomial.adjoin_range_X, Algebra.map_top]
    exact (AlgHom.range_eq_top _).2 (Ideal.Quotient.mkₐ_surjective E _)
  have hfg := fg_adjoin_of_finite (Set.finite_range (secCoord Q' y))
    (by rintro _ ⟨m, rfl⟩; exact SecAlgFinite.coord_integral h1 Q g y hy hg m)
  rw [htop, Algebra.top_toSubmodule] at hfg
  exact ⟨hfg⟩
end SecAlgFinite
end GroundTheory.Heights₂.Heights.Vertical
