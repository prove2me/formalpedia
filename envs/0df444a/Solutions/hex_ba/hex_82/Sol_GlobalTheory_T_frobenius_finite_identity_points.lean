-- Prove2me | solution 1 for GlobalTheory.T.frobenius_finite_identity_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:58:03.153193+00:00
-- url     : https://prove2.me/submissions/f8eb24b6-7874-4083-9f24-52ce74520339

import Mathlib
import Definitions.hex_8d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusFiniteIdentityPoints
import Mathlib
import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_03.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusFiniteIdentityPointsStatement
import Theorems.hex_21.hex_2d.Thm_GlobalTheory_CurveRootGeometry_FrobFin_isFinite_frob
import Theorems.hex_34.hex_16.Thm_GlobalTheory_VB_natCast_eq_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (q : ℕ) [Fact q.Prime] (k : Type) [Field k] [PerfectField k] [CharP k q] (C : Scheme.{0}) [Algebra k Γ(C, ⊤)], LocallyOfFiniteType (strHom k C) → IsFinite (frob C q (natCast_eq_zero C q k)) ∧ ∀ x : C, frob C q (natCast_eq_zero C q k) x = x := by
  first | exact @GlobalTheory.CurveRootGeometry.FrobFin.isFinite_frob | exact GlobalTheory.CurveRootGeometry.FrobFin.isFinite_frob | (intros; apply GlobalTheory.CurveRootGeometry.FrobFin.isFinite_frob <;> assumption)
end _root_.GlobalTheory.T
