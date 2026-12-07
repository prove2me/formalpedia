-- Prove2me | solution 1 for GlobalTheory.T.galoisRepresentationTateModule_baseChange_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:23:31.665577+00:00
-- url     : https://prove2.me/submissions/b8a3fc8b-9f61-4805-9912-93e946858ba0

import Mathlib
import Definitions.hex_f7.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisRepresentationTateModuleBaseChangeEqOneIff
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_1a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisRepresentationTateModuleBaseChangeEqOneIffStatement
import Theorems.hex_96.hex_fa.Thm_GlobalTheory_TateBaseChange_galTate_baseChange_eq_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K L Ω : Type) [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω] (A : Over (Sp K)) [GrpObj A] [IsCommMonObj A] [IsCommMonObj ((Over.pullback (spMap (algebraMap K L))).obj A)] (l : ℕ) [Fact l.Prime] (σ : Ω ≃ₐ[L] Ω), galTate ((Over.pullback (spMap (algebraMap K L))).obj A) l σ = 1 ↔ galTate A l (σ.restrictScalars K) = 1 := by
  first | exact @GlobalTheory.TateBaseChange.galTate_baseChange_eq_one_iff | exact GlobalTheory.TateBaseChange.galTate_baseChange_eq_one_iff | (intros; apply GlobalTheory.TateBaseChange.galTate_baseChange_eq_one_iff <;> assumption)
end _root_.GlobalTheory.T
