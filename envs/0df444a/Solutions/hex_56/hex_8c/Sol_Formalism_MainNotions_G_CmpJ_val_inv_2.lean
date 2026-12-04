-- Prove2me | solution 2 for Formalism.MainNotions.G.CmpJ.val_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:50:47.080472+00:00
-- url     : https://prove2.me/submissions/fe1d499e-e81d-43f7-bfca-78e52fb1f30a

import Definitions.hex_bd.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_ComparisonZeroWeightBase
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_22.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_AlgebraMapUnitZpow
import Theorems.hex_07.hex_4a.Thm_Formalism_MainNotions_G_CmpJ_val_ne_zero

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
theorem _root_.solution (val : AddValuation LL (WithTop ℤ)) {x : LL} {m : ℤ} (hx : val x = (m : WithTop ℤ)) :
    val x⁻¹ = ((-m : ℤ) : WithTop ℤ) := by
  have h0 := val_ne_zero val hx
  have h1 : val x⁻¹ + val x = 0 := by rw [← AddValuation.map_mul, inv_mul_cancel₀ h0, AddValuation.map_one]
  have h2 : val x⁻¹ ≠ ⊤ := by
    rw [Ne, AddValuation.top_iff]
    exact inv_ne_zero h0
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.1 h2
  rw [← hq, hx, ← WithTop.coe_add] at h1
  have h3 : q + m = 0 := by exact_mod_cast h1
  rw [← hq]
  congr 1
  omega
end Formalism.MainNotions.G.CmpJ
