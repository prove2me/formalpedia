-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.unit_of_val_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:20:09.578097+00:00
-- url     : https://prove2.me/submissions/a29b5a77-92c9-4055-b961-b883895f93c7

import Definitions.hex_bd.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_ComparisonZeroWeightBase
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_22.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_AlgebraMapUnitZpow
import Theorems.hex_07.hex_4a.Thm_Formalism_MainNotions_G_CmpJ_val_ne_zero
import Theorems.hex_56.hex_8c.Thm_Formalism_MainNotions_G_CmpJ_val_inv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.L2.G.Cmp IsDiscreteValuationRing
variable {LL O Kf : Type} [Field LL] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
namespace Formalism.MainNotions.G.CmpJ
theorem _root_.solution (hinj : Function.Injective (algebraMap O Kf)) (e : LL →+* Kf) (val : AddValuation LL (WithTop ℤ))
    (hint : ∀ x, (0 : WithTop ℤ) ≤ val x ↔ e x ∈ Set.range (algebraMap O Kf)) {x : LL}
    (hx : val x = ((0 : ℤ) : WithTop ℤ)) : ∃ ζ : Oˣ, e x = algebraMap O Kf ζ := by
  have h0 := val_ne_zero val hx
  obtain ⟨o1, h1⟩ := (hint x).1 (by rw [hx]; exact le_refl _)
  obtain ⟨o2, h2⟩ := (hint x⁻¹).1 (by rw [val_inv val hx]; exact le_refl _)
  have h3 : o1 * o2 = 1 := by
    apply hinj
    rw [map_mul, h1, h2, ← map_mul, mul_inv_cancel₀ h0, map_one, map_one]
  exact ⟨Units.mkOfMulEqOne o1 o2 h3, h1.symm⟩
end Formalism.MainNotions.G.CmpJ
