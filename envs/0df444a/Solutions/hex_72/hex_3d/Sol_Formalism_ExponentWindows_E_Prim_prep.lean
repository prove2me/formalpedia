-- Prove2me | solution 1 for Formalism.ExponentWindows.E.Prim.prep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:50:03.573505+00:00
-- url     : https://prove2.me/submissions/22b00d5f-fb89-43fa-b138-9150c51094c6

import Mathlib
import Definitions.hex_aa.hex_6a.Def_Formalism_DistinguishedUnitIdeals_FrobeniusCoboundedArc
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_15.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFull
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
import Definitions.hex_6e.hex_e6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaC
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Theorems.hex_8d.hex_03.Thm_Formalism_ExponentWindows_E_Prim_QQ_mul
import Theorems.hex_a8.hex_a4.Thm_Formalism_ExponentWindows_E_Prim_QQ_map
import Theorems.hex_55.hex_77.Thm_Formalism_ExponentWindows_E_Prim_isUnit_one_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.Prim
open PowerSeries
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows.E.Prim
theorem _root_.solution [IsLocalRing O] {l : O} (hl : ¬ IsUnit l) [IsAdicComplete (Ideal.span {l}) O]
    {x : PowerSeries O} {d : ℕ} (hx : QQ l x d) :
    ∃ (E : Polynomial O) (u : PowerSeries O), E.Monic ∧ E.natDegree = d ∧
      (∀ i < d, l ∣ E.coeff i) ∧ IsUnit u ∧ x = u * (E : PowerSeries O) := by
  obtain ⟨v, a, hv, rfl⟩ := hx
  obtain ⟨vi, hvi⟩ := hv.exists_right_inv
  have hI : Ideal.span {l} ≠ ⊤ := Ideal.span_singleton_ne_top hl
  have : Nontrivial (O ⧸ Ideal.span {l}) := Ideal.Quotient.nontrivial_iff.2 hI
  set g : PowerSeries O := X ^ d + C l * (vi * a) with hg
  have hl0 : Ideal.Quotient.mk (Ideal.span {l}) l = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self l)
  have hmap : g.map (Ideal.Quotient.mk (Ideal.span {l})) = X ^ d := by
    rw [hg, map_add, map_mul, map_pow, map_X, map_C, hl0, map_zero, zero_mul, add_zero]
  have hord : (g.map (Ideal.Quotient.mk (Ideal.span {l}))).order.toNat = d := by
    rw [hmap, order_X_pow]
    rfl
  have H : g.IsWeierstrassDivisorAt (Ideal.span {l}) := by
    unfold IsWeierstrassDivisorAt
    rw [hord, hg, map_add, coeff_X_pow_self, coeff_C_mul]
    exact isUnit_one_add hl _
  have hdv := H.isWeierstrassDivisionAt_div_mod (X ^ d)
  set q := H.div (X ^ d)
  set r := H.mod (X ^ d)
  have h1 : r.degree < d := by
    have := hdv.degree_lt
    rwa [hord] at this
  have h2 : (X : PowerSeries O) ^ d = g * q + r := hdv.eq_mul_add
  have hm : (Polynomial.X ^ d - r).Monic := Polynomial.monic_X_pow_sub h1
  have hnd : (Polynomial.X ^ d - r).natDegree = d := by
    apply Polynomial.natDegree_eq_of_degree_eq_some
    rw [Polynomial.degree_sub_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.degree_X_pow]
  have hE : ((Polynomial.X ^ d - r : Polynomial O) : PowerSeries O) = g * q := by
    rw [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X, h2]
    ring
  have hq : IsUnit q := by
    rw [isUnit_iff_constantCoeff]
    have hcd : (Polynomial.X ^ d - r : Polynomial O).coeff d = 1 := by
      have := hm.coeff_natDegree
      rwa [hnd] at this
    have h3 := congrArg (coeff d) hE
    rw [Polynomial.coeff_coe, hcd, hg, add_mul, map_add,
      coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, mul_assoc, coeff_C_mul,
      coeff_zero_eq_constantCoeff_apply] at h3
    have h4 : constantCoeff q = 1 + l * (-(coeff d (vi * a * q))) := by
      rw [h3]; ring
    rw [h4]
    exact isUnit_one_add hl _
  obtain ⟨qi, hqi⟩ := hq.exists_right_inv
  refine ⟨Polynomial.X ^ d - r, v * qi, hm, hnd, fun i hi => ?_,
    hv.mul (IsUnit.of_mul_eq_one q (by rw [mul_comm]; exact hqi)), ?_⟩
  · have := hdv.coeff_f_sub_r_mem (i := i) (by rwa [hord])
    rw [Ideal.mem_span_singleton] at this
    have e : coeff i ((X : PowerSeries O) ^ d - (r : PowerSeries O)) =
        (Polynomial.X ^ d - r : Polynomial O).coeff i := by
      rw [← Polynomial.coeff_coe, Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X]
    rwa [e] at this
  · rw [hE, hg]
    linear_combination (-(C l * a)) * hvi - (v * (X ^ d + C l * (vi * a))) * hqi
end Formalism.ExponentWindows.E.Prim
