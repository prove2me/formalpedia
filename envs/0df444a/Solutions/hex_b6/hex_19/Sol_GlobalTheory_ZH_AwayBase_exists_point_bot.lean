-- Prove2me | solution 1 for GlobalTheory.ZH.AwayBase.exists_point_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:33:40.422688+00:00
-- url     : https://prove2.me/submissions/0eb18f12-24d9-48e0-95ed-c7ec9c0d2aa8

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
import Theorems.hex_e8.hex_1f.Thm_GlobalTheory_ZH_AwayBase_exists_point
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open Classical
open NumberField
variable (K : Type) [Field K] [NumberField K] (n : ℕ)
namespace GlobalTheory.ZH
namespace AwayBase
theorem _root_.solution [NeZero n] (p : ℕ) [Fact p.Prime] (hp : p.Coprime n) :
    ∃ y : (⊥ : Subalgebra (AwayBase K n) (FractionRing (AwayBase K n))) →+* PadicAlgCl p,
      ∀ a, ‖y (algebraMap (AwayBase K n) _ a)‖ ≤ 1 := by
  obtain ⟨φ, hφ, -⟩ := AwayBase.exists_point K n p hp
  exact ⟨φ.comp (Algebra.botEquivOfInjective (IsFractionRing.injective _ _)).toRingEquiv.toRingHom, fun a => hφ _⟩
end AwayBase
end GlobalTheory.ZH
