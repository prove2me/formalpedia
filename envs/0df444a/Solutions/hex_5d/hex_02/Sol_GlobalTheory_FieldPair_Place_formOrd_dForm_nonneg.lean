-- Prove2me | solution 1 for GlobalTheory.FieldPair.Place.formOrd_dForm_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:20:34.882226+00:00
-- url     : https://prove2.me/submissions/960b9c70-b6d8-4058-9a61-6269d9a4571b

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_7b.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOrdDFormNonneg
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_03.hex_74.Thm_GlobalTheory_FieldPair_Place_IsFormOrd_ne_zero
import Theorems.hex_c1.hex_57.Thm_GlobalTheory_FieldPair_Place_exists_isFreeGen
import Theorems.hex_c9.hex_cd.Thm_GlobalTheory_FieldPair_Place_formOrd_smul_toRat
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_FieldPair_Place_ord_nonneg_iff
import Theorems.hex_1a.hex_5e.Thm_GlobalTheory_TopForm_exists_isFreeGen
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TopForm.formMap_dForm



set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.Place
namespace GlobalTheory.FieldPair.Place
theorem _root_.solution : ∀ {k K : Type} [Field k] [CharZero k] [Field K] (c : k →+* K) (n : ℕ) (x : Fin n → K) (E : Place c),
  TrBasis c x → (∀ i, x i ∈ E.ring) → 0 ≤ E.formOrd (dForm c x) := by
  intro k K _ _ _ c n x E hx hmem
  let y : Fin n → E.ring := fun i => ⟨x i, hmem i⟩
  have e₁ : E.toRat n (dForm E.const y) = dForm c x := by
    exact formMap_dForm (α := E.const) (β := c) E.ring.subtype rfl y
  obtain ⟨ω, hω⟩ := E.exists_isFreeGen hx
  obtain ⟨a, ha⟩ := hω.2 (dForm E.const y)
  rw [← e₁, ← ha, map_smulₛₗ]
  by_cases h0 : (a : K) = 0
  · have hz : (E.ring.subtype a) • E.toRat n ω = 0 := by
      change (a : K) • _ = 0
      rw [h0, zero_smul]
    rw [hz, formOrd, dif_neg]
    rintro ⟨b, hb⟩
    exact hb.ne_zero rfl
  · change 0 ≤ E.formOrd ((a : K) • E.toRat n ω)
    rw [E.formOrd_smul_toRat hω h0]
    exact (E.ord_nonneg_iff h0).2 a.2
end GlobalTheory.FieldPair.Place
