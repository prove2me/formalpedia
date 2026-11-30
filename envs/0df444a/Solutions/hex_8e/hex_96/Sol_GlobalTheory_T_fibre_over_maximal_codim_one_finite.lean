-- Prove2me | solution 1 for GlobalTheory.T.fibre_over_maximal_codim_one_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:23:24.718435+00:00
-- url     : https://prove2.me/submissions/2b86a467-2a80-4dbd-85fd-9ba6ac34ef81

import Mathlib
import Definitions.hex_d7.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreOverMaximalCodimOneFinite
import Mathlib
import Definitions.hex_52.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdEqZeroOfUnderEqBot
import Definitions.hex_af.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreOverMaximalCodimOneFiniteStatement
import Theorems.hex_34.hex_d0.Thm_GlobalTheory_SteinFibre_finite_coheight_one_and_exists_specializes
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) [IsIntegral X] [IsNoetherian X] [Ring.DimensionLEOne Γ(X, ⊤)] (P : Ideal Γ(X, ⊤))
    (t : Γ(X, ⊤)), P.IsMaximal → t ∈ P → t ≠ 0 →
      {z : X | GlobalTheory.SteinFibre.under z = P ∧ Order.coheight z = 1}.Finite ∧
      ∀ x : X, GlobalTheory.SteinFibre.under x = P → ∃ z : X, GlobalTheory.SteinFibre.under z = P ∧ Order.coheight z = 1 ∧ z ⤳ x := by
  first | exact @GlobalTheory.SteinFibre.finite_coheight_one_and_exists_specializes | exact GlobalTheory.SteinFibre.finite_coheight_one_and_exists_specializes | (intros; apply GlobalTheory.SteinFibre.finite_coheight_one_and_exists_specializes <;> assumption)
end _root_.GlobalTheory.T
