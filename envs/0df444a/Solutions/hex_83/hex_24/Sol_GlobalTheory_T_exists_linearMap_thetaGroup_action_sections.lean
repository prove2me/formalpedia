-- Prove2me | solution 1 for GlobalTheory.T.exists_linearMap_thetaGroup_action_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:03:54.998934+00:00
-- url     : https://prove2.me/submissions/5a9f6d1b-2a2e-44f4-9fdd-1fc0c986534a

import Mathlib
import Definitions.hex_c4.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearMapThetaGroupActionSections
import Definitions.hex_67.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamExt
import Definitions.hex_32.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearMapThetaGroupActionSectionsStatement
import Theorems.hex_8f.hex_6e.Thm_GlobalTheory_Mum_Desc_exists_linear_isActOf
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.Mum.Desc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (A : PolAV (Sp (FractionRing R))) (F : Type) [Field F] [Algebra (FractionRing R) F] (N : ℕ) (θ : ThetaGrp A.A A.L (N : ℤ) (TFK (R := R) F)), ∃ b : SecF A F N →ₗ[F] SecF A F N, ∀ t t' : SecF A F N, IsActOf A.A A.L N θ t t' ↔ t' = b t := by
  first | exact @GlobalTheory.Mum.Desc.exists_linear_isActOf | exact GlobalTheory.Mum.Desc.exists_linear_isActOf | (intros; apply GlobalTheory.Mum.Desc.exists_linear_isActOf <;> assumption)
end _root_.GlobalTheory.T
