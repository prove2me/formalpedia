-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.vLEO_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:21:39.525142+00:00
-- url     : https://prove2.me/submissions/589c223c-3a97-4635-9391-fa53fb724a3f

import Definitions.hex_a1.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudBoundOfPropAndWeylDimension
import Definitions.hex_76.hex_13.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_NLeDAll
import Definitions.hex_c8.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoSumBoundOfMapsSplitting
import Definitions.hex_3b.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorizationBoundMonoLattices
import Definitions.hex_f0.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorsLEOfFintype
import Theorems.hex_73.hex_be.Thm_Formalism_MainNotions_flipOneThree_Pf_vO_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ} {z1 z2 : O}
    (h1 : z1 ≠ 0) (h2 : z2 ≠ 0) {D1 D2 : ℝ} (v1 : vLEO p z1 D1) (v2 : vLEO p z2 D2) :
    vLEO p (z1 * z2) (D1 + D2) := by
  obtain ⟨q1, e1, l1⟩ := v1
  obtain ⟨q2, e2, l2⟩ := v2
  rw [vO_eq h1] at e1
  rw [vO_eq h2] at e2
  have e1' := WithTop.coe_injective e1
  have e2' := WithTop.coe_injective e2
  have hv1 : IsDiscreteValuationRing.addVal O z1 ≠ ⊤ := fun h => h1 (IsDiscreteValuationRing.addVal_eq_top_iff.1 h)
  have hv2 : IsDiscreteValuationRing.addVal O z2 ≠ ⊤ := fun h => h2 (IsDiscreteValuationRing.addVal_eq_top_iff.1 h)
  refine ⟨q1 + q2, ?_, by push_cast; linarith⟩
  rw [vO_eq (mul_ne_zero h1 h2), IsDiscreteValuationRing.addVal_mul, ENat.toNat_add hv1 hv2, ← e1', ← e2']
  congr 1
  push_cast
  ring
end Formalism.MainNotions.flipOneThree.Pf
