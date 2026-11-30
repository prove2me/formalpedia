-- Prove2me | solution 1 for GlobalTheory.T.exists_ringHom_field_common_denom_of_mem_isAffineOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:24:57.943977+00:00
-- url     : https://prove2.me/submissions/14ef160b-5700-4e55-a16a-f809cf4d97cf

import Mathlib
import Definitions.hex_c8.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenExistsFieldPointBasicOpenCommonDenomAl
import Mathlib
import Definitions.hex_db.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenExistsFieldPointBasicOpenCommonDenomAlStatement
import Theorems.hex_ba.hex_40.Thm_GlobalTheory_affineOpen_exists_field_point_basicOpen_commonDenom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U) (p : X), p ∈ U → ∃ (K : Type) (_ : Field K) (ψ : Γ(X, U) →+* K), (∀ g, ψ g ≠ 0 → p ∈ X.basicOpen g) ∧ ∀ (ι : Type) [Fintype ι] (m : ι → K), ∃ (a : ι → Γ(X, U)) (t : Γ(X, U)), ψ t ≠ 0 ∧ ∀ i, m i * ψ t = ψ (a i) := by
  first | exact @GlobalTheory.affineOpen_exists_field_point_basicOpen_commonDenom | exact GlobalTheory.affineOpen_exists_field_point_basicOpen_commonDenom | (intros; apply GlobalTheory.affineOpen_exists_field_point_basicOpen_commonDenom <;> assumption)
end _root_.GlobalTheory.T
