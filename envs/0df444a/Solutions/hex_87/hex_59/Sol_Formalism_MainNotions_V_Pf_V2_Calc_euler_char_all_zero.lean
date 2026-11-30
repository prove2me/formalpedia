-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.euler_char_all_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:37:35.022001+00:00
-- url     : https://prove2.me/submissions/b2e0d70d-cb8b-4402-acfa-55695900d5f8

import Definitions.hex_cb.hex_a4.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerZeroSectionVanishing
import Definitions.hex_cf.hex_b5.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_SumPowersetFinSucc
import Theorems.hex_97.hex_ae.Thm_Formalism_MainNotions_V_Pf_V2_Calc_sum_powerset_fin_succ
import Theorems.hex_02.hex_5a.Thm_Formalism_MainNotions_V_Pf_V2_Calc_chi_cons_of_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open Finset
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution (ts : List (Deg k × R)) : ∀ (F : GMod B R k),
    (∀ p ∈ ts, ∀ x : F.M, p.2 • x = 0) → ∀ m,
      chi ts F m = ∑ I ∈ (Finset.univ : Finset (Fin ts.length)).powerset,
        (-1 : ℤ) ^ I.card * ((Module.length B (F.gr (m - ∑ i ∈ I, (ts.get i).1))).toNat : ℤ) := by
  induction ts with
  | nil =>
    intro F _ m
    have : (Finset.univ : Finset (Fin ([] : List (Deg k × R)).length)) = ∅ := rfl
    rw [this, Finset.powerset_empty, Finset.sum_singleton, Finset.sum_empty, sub_zero,
      Finset.card_empty, pow_zero, one_mul]
    rfl
  | cons p ts ih =>
    obtain ⟨d, s⟩ := p
    intro F h m
    have hs : ∀ x : F.M, s • x = 0 := h (d, s) List.mem_cons_self
    have hts : ∀ p ∈ ts, ∀ x : F.M, p.2 • x = 0 := fun p hp => h p (List.mem_cons_of_mem _ hp)
    rw [chi_cons_of_zero ts F d s hs m, ih F hts m, ih F hts (m - d)]
    show _ = ∑ I ∈ (Finset.univ : Finset (Fin (ts.length + 1))).powerset,
        (-1 : ℤ) ^ I.card *
          ((Module.length B (F.gr (m - ∑ i ∈ I, (((d, s) :: ts).get i).1))).toNat : ℤ)
    rw [sum_powerset_fin_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    have hsum : ∀ J : Finset (Fin ts.length),
        ∑ i ∈ J.image Fin.succ, (((d, s) :: ts).get i).1 = ∑ j ∈ J, (ts.get j).1 := fun J => by
      rw [Finset.sum_image (fun a _ b _ hab => Fin.succ_injective _ hab)]
      rfl
    have h0 : ∀ J : Finset (Fin ts.length), (0 : Fin (ts.length + 1)) ∉ J.image Fin.succ :=
      fun J => by
        simp only [mem_image, not_exists, not_and]
        exact fun j _ => Fin.succ_ne_zero j
    congr 1
    · refine Finset.sum_congr rfl fun J _ => ?_
      rw [hsum, Finset.card_image_of_injective _ (Fin.succ_injective _)]
    · refine Finset.sum_congr rfl fun J _ => ?_
      rw [Finset.sum_insert (h0 J), Finset.card_insert_of_notMem (h0 J), hsum,
        Finset.card_image_of_injective _ (Fin.succ_injective _), pow_succ]
      have : m - d - ∑ j ∈ J, (ts.get j).1
          = m - ((((d, s) :: ts).get (0 : Fin (ts.length + 1))).1 + ∑ j ∈ J, (ts.get j).1) := by
        show _ = m - (d + _)
        rw [sub_sub]
      rw [this]
      ring
end Formalism.MainNotions.V.Pf.V2.Calc
