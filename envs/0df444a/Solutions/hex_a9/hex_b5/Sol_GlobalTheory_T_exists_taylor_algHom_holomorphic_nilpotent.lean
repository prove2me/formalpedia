-- Prove2me | solution 1 for GlobalTheory.T.exists_taylor_algHom_holomorphic_nilpotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T00:46:43.151627+00:00
-- url     : https://prove2.me/submissions/3f215e33-a289-478d-8de5-132f791ddb60

import Mathlib
import Definitions.hex_ab.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTaylorAlgHomHolomorphicNilpotent
import Definitions.hex_3a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTaylorExpansionOrderOne
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTaylorAlgHomHolomorphicNilpotentStatement
import Theorems.hex_3a.hex_cd.Thm_GlobalTheory_AnPer_exists_taylor_algHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj Filter Topology TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.AnPer GlobalTheory.PeriodFamily
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {I : Type} [Fintype I] [DecidableEq I] {R : Type} [CommRing R] [Algebra ℂ R] (N : ℕ) (t : I → R), (∀ s : Fin (N + 1) → I, ∏ a, t (s a) = 0) → ∀ (V : Opens (I → ℂ)), 0 ∈ V → ∃ θ : Hol V →ₐ[ℂ] R, ∀ f, θ f = _root_.GlobalTheory.PeriodFamily.taylor N t f.fn := by
  first | exact @GlobalTheory.AnPer.exists_taylor_algHom | exact GlobalTheory.AnPer.exists_taylor_algHom | (intros; apply GlobalTheory.AnPer.exists_taylor_algHom <;> assumption)
end _root_.GlobalTheory.T
