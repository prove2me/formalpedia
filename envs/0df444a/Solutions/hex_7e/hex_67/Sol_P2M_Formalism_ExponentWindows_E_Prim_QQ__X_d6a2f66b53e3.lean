-- Prove2me | solution 1 for P2M_Formalism_ExponentWindows_E_Prim_QQ__X_d6a2f66b53e3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:57:51.348132+00:00
-- url     : https://prove2.me/submissions/82919698-e696-4ebe-aa73-d49754ea54df

import Mathlib
import Definitions.hex_aa.hex_6a.Def_Formalism_DistinguishedUnitIdeals_FrobeniusCoboundedArc
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_15.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFull
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
import Definitions.hex_6e.hex_e6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaC
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Theorems.hex_8d.hex_03.Thm_Formalism_ExponentWindows_E_Prim_QQ_mul
import Theorems.hex_0d.hex_a1.Thm_Formalism_ExponentWindows_E_Prim_QQ_pow
import Theorems.hex_db.hex_95.Thm_Formalism_ExponentWindows_E_Prim_QQ_unit_mul
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply



set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.Prim
open PowerSeries
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows.E.Prim
theorem _root_.solution {B : Base O} (h3 : B.E3) (h1 : 1 ≤ B.ℓ) : QQ (B.ℓ : O) (B.φ X) B.ℓ := by
  obtain ⟨u, hu⟩ := h3
  have hq : QQ (B.ℓ : O) B.q 1 := ⟨1, 1, isUnit_one, by simp [Base.q]⟩
  have hX : QQ (B.ℓ : O) (X : PowerSeries O) 1 := ⟨1, 0, isUnit_one, by simp⟩
  have h := QQ.unit_mul u.isUnit (hX.mul (hq.pow (B.ℓ - 1)))
  have he : 1 + 1 * (B.ℓ - 1) = B.ℓ := by omega
  rw [he] at h
  rw [hu, mul_assoc]
  exact h
end Formalism.ExponentWindows.E.Prim
