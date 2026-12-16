-- Prove2me | solution 1 for GlobalTheory.T.exists_point_translates_in_open_semiAbelian_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:05:29.215147+00:00
-- url     : https://prove2.me/submissions/1ca59fea-10a4-47f2-a9e5-68ffd11842ef

import Mathlib
import Definitions.hex_a8.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointTranslatesInOpenSemiAbelianLocal
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_f7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointTranslatesInOpenSemiAbelianLocalStatement
import Theorems.hex_36.hex_8e.Thm_GlobalTheory_ShearMeet_exists_fst_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsLocalRing R] (G : Over (Sp R)) [GrpObj G], IsSemiAbelian G → ∀ V : G.left.Opens, (∃ y₀ ∈ V, G.hom y₀ = closedPoint R) → ∀ y : G.left, ∃ z : (G ⊗ G).left, (fst G G).left z = y ∧ (fst G G * snd G G).left z ∈ V ∧ (fst G G * (snd G G)⁻¹).left z ∈ V := by
  first | exact @GlobalTheory.ShearMeet.exists_fst_mul_mem | exact GlobalTheory.ShearMeet.exists_fst_mul_mem | (intros; apply GlobalTheory.ShearMeet.exists_fst_mul_mem <;> assumption)
end _root_.GlobalTheory.T
