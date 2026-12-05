-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.ptSelf_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:08:44.64451+00:00
-- url     : https://prove2.me/submissions/7762c0b4-7778-4afb-a173-2a9595c6152b

import Definitions.hex_34.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTEig
import Definitions.hex_41.hex_04.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEig2
import Definitions.hex_a0.hex_b7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTDone
import Theorems.hex_bd.hex_5e.Thm_Formalism_L2_FormalSeriesBounds_FBChart_rawSelf_u_integral
import Theorems.hex_9f.hex_57.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_inv
import Theorems.hex_c7.hex_8c.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_mul
import Theorems.hex_86.hex_b2.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_neg
import Theorems.hex_f5.hex_14.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_pow
import Theorems.hex_e3.hex_59.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_prod
import Theorems.hex_88.hex_4b.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_refl
import Theorems.hex_85.hex_13.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_sum
import Theorems.hex_67.hex_9f.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_trans
import Theorems.hex_31.hex_5c.Thm_Formalism_L2_FormalSeriesBounds_IndAr_cast_q
import Theorems.hex_5a.hex_6f.Thm_Formalism_L2_FormalSeriesBounds_IndAr_exists_ge_of_mm_fin
import Theorems.hex_81.hex_a5.Thm_Formalism_L2_FormalSeriesBounds_IndAr_frob_cg
import Theorems.hex_58.hex_51.Thm_Formalism_L2_FormalSeriesBounds_IndAr_ge_l_pow_d
import Theorems.hex_d0.hex_0f.Thm_Formalism_L2_FormalSeriesBounds_IndAr_ge_of_mul_unit
import Theorems.hex_2e.hex_5b.Thm_Formalism_L2_FormalSeriesBounds_IndAr_ge_of_unit_mul
import Theorems.hex_7b.hex_d7.Thm_Formalism_L2_FormalSeriesBounds_IndAr_ge_prod
import Theorems.hex_83.hex_86.Thm_Formalism_L2_FormalSeriesBounds_IndAr_ne_zero_of_v
import Theorems.hex_fc.hex_71.Thm_Formalism_L2_FormalSeriesBounds_IndAr_tendsto_pow_lk
import Theorems.hex_a6.hex_96.Thm_Formalism_L2_FormalSeriesBounds_IndAr_units_of_sep
import Theorems.hex_3b.hex_9d.Thm_Formalism_L2_FormalSeriesBounds_IndAr_v_inv
import Theorems.hex_86.hex_8f.Thm_Formalism_L2_FormalSeriesBounds_IndAr_v_pow
import Theorems.hex_cc.hex_a6.Thm_Formalism_L2_FormalSeriesBounds_IndAr_valuation_ge_mul_of_nonneg
import Theorems.hex_94.hex_ae.Thm_Formalism_L2_FormalSeriesBounds_IndAr_valuation_nonneg_of_zero
import Theorems.hex_be.hex_1b.Thm_Formalism_L2_FormalSeriesBounds_OActSelf_oActSelf_holds
import Theorems.hex_b5.hex_0d.Thm_Formalism_L2_FormalSeriesBounds_RawChart_add_mem
import Theorems.hex_32.hex_30.Thm_Formalism_L2_FormalSeriesBounds_RawChart_neg_mem
import Theorems.hex_e5.hex_16.Thm_Formalism_L2_FormalSeriesBounds_RawChart_teich_mem
import Theorems.hex_5e.hex_76.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKey_keyEig_holds
import Theorems.hex_ff.hex_d8.Thm_Formalism_L2_FormalSeriesBounds_VLim_mul_right
import Theorems.hex_cf.hex_6f.Thm_Formalism_L2_FormalSeriesBounds_addCvSelf_holds
import Theorems.hex_9a.hex_fc.Thm_Formalism_L2_FormalSeriesBounds_allStartSelf_of_eig
import Theorems.hex_36.hex_47.Thm_Formalism_L2_FormalSeriesBounds_hStabSelf_holds
import Theorems.hex_67.hex_5f.Thm_Formalism_L2_FormalSeriesBounds_limSelf_holds
import Theorems.hex_6d.hex_70.Thm_Formalism_L2_FormalSeriesBounds_ptExSelf_of_start
import Theorems.hex_39.hex_fc.Thm_Formalism_L2_FormalSeriesBounds_ptSelf_of
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
namespace IndAr
variable {C : Type} [Field C] {V : VF C}
private theorem ge_mul_lemma_2 {w w' : ℝ} {a b : C} (ha : V.Ge w a) (hb : V.Ge w' b) : V.Ge (w + w') (a * b) := by
  unfold VF.Ge at *
  rw [AddValuation.map_mul, WithTop.coe_add]
  exact add_le_add ha hb
end IndAr
end Formalism.L2.FormalSeriesBounds
end
end
section
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
namespace IndAr
variable {C : Type} [Field C] {V : VF C}
private theorem ge_one_lemma_5 : V.Ge 0 (1 : C) := by
  unfold VF.Ge
  rw [AddValuation.map_one]
  simp
end IndAr
end Formalism.L2.FormalSeriesBounds
end
end
section
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
namespace IndAr
variable {C : Type} [Field C] {V : VF C}
private theorem ge0_pow_lemma_8 {a : C} (ha : V.Ge 0 a) (n : ℕ) : V.Ge 0 (a ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ge_one_lemma_5
  | succ n ih =>
    rw [pow_succ]
    have h := ge_mul_lemma_2 ih ha
    rwa [add_zero] at h
end IndAr
end Formalism.L2.FormalSeriesBounds
end
end
section
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
namespace IndAr
variable {C : Type} [Field C] {V : VF C}
private theorem ge_add_lemma {w : ℝ} {a b : C} (ha : V.Ge w a) (hb : V.Ge w b) : V.Ge w (a + b) :=
  le_trans (le_min ha hb) (V.v.map_add a b)
end IndAr
end Formalism.L2.FormalSeriesBounds
end
end
section
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
namespace IndAr
variable {C : Type} [Field C] {V : VF C}
private theorem ge_mono_lemma_3 {w w' : ℝ} {a : C} (ha : V.Ge w a) (h : w' ≤ w) : V.Ge w' a :=
  le_trans (WithTop.coe_le_coe.2 h) ha
end IndAr
end Formalism.L2.FormalSeriesBounds
end
end
section
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
namespace IndAr
variable {C : Type} [Field C] {V : VF C}
private theorem ge_neg_lemma_4 {w : ℝ} {a : C} (ha : V.Ge w a) : V.Ge w (-a) := by
  unfold VF.Ge at *
  rwa [AddValuation.map_neg]
end IndAr
end Formalism.L2.FormalSeriesBounds
end
end
section
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
namespace IndAr
variable {C : Type} [Field C] {V : VF C}
private theorem ge_zero_lemma_6 (w : ℝ) : V.Ge w (0 : C) := by
  unfold VF.Ge
  rw [AddValuation.map_zero]
  exact le_top
end IndAr
end Formalism.L2.FormalSeriesBounds
end
end
section
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
namespace IndAr
variable {C : Type} [Field C] {V : VF C}
private theorem ge_sum_lemma_7 {ι : Type} (s : Finset ι) {f : ι → C} {w : ℝ} (h : ∀ i ∈ s, V.Ge w (f i)) :
    V.Ge w (∑ i ∈ s, f i) := by
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.sum_empty]
    exact ge_zero_lemma_6 w
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact ge_add_lemma (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end IndAr
end Formalism.L2.FormalSeriesBounds
end
end
section
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
namespace IndAr
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {d : ℕ} [NeZero d]
theorem entry_cg (em : ZMod d → O →+* C) (hint : ∀ a x, V.Ge 0 (em a x)) (xs : ZMod d × ZMod d → O) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hfrob : ∀ t b, V.Ge δ (em (b + 1) (xs t) - em b (xs t) ^ V.l))
    (hsep : ∀ t : ZMod d × ZMod d, t.1 ≠ t.2 → V.v (em t.1 (xs t) - em t.2 (xs t)) = 0)
    (a b : ZMod d) (s : ℕ) :
    V.Ge 0 (∏ t ∈ TT d, fac V em xs a b s t) ∧
      Cg V δ (∏ t ∈ TT d, fac V em xs a b s t) (if b = a + (s : ZMod d) then 1 else 0) := by
  have hunit : ∀ t ∈ TT d, ∀ c : ZMod d, V.v (em c (xs t)) = 0 := by
    intro t ht c
    have ht' : t.1 ≠ t.2 := (Finset.mem_filter.1 ht).2
    exact units_of_sep em hint (xs t) hδ0 (hfrob t) t.1 t.2 (hsep t ht') c
  have hK : ∀ t ∈ TT d, Cg V δ (em b (xs t) * (em a (xs t))⁻¹ ^ (V.l ^ s))
      (em b (xs t) * (em (a + (s : ZMod d)) (xs t))⁻¹) := by
    intro t ht
    have hu := hunit t ht
    have h1 : Cg V δ ((em a (xs t)) ^ (V.l ^ s)) (em (a + (s : ZMod d)) (xs t)) :=
      frob_cg em hint (xs t) (hfrob t) a s
    have h2 : Cg V δ ((em a (xs t)) ^ (V.l ^ s))⁻¹ (em (a + (s : ZMod d)) (xs t))⁻¹ :=
      Cg.inv (v_pow (hu a) _) (hu _) h1
    rw [inv_pow]
    exact Cg.mul (hint b (xs t)) (valuation_nonneg_of_zero (v_inv (hu _))) (Cg.refl δ _) h2
  have hKint : ∀ t ∈ TT d, V.Ge 0 (em b (xs t) * (em a (xs t))⁻¹ ^ (V.l ^ s)) := fun t ht =>
    valuation_ge_mul_of_nonneg (hint b (xs t)) (ge0_pow_lemma_8 (valuation_nonneg_of_zero (v_inv (hunit t ht a))) _)
  have hfac_int : ∀ t ∈ TT d, V.Ge 0 (fac V em xs a b s t) := by
    intro t ht
    unfold fac
    apply ge_neg_lemma_4
    apply ge_sum_lemma_7
    intro j _
    exact ge0_pow_lemma_8 (hKint t ht) j
  refine ⟨ge_prod _ hfac_int, ?_⟩
  split_ifs with hb
  · have hone : ∀ t ∈ TT d, Cg V δ (fac V em xs a b s t) 1 := by
      intro t ht
      have hu := hunit t ht
      have hr : em b (xs t) * (em (a + (s : ZMod d)) (xs t))⁻¹ = 1 := by
        rw [hb]
        exact mul_inv_cancel₀ (ne_zero_of_v (hu _))
      have hK1 := hK t ht
      rw [hr] at hK1
      have hs : Cg V δ (∑ j ∈ Finset.range (V.l ^ d - 1), (em b (xs t) * (em a (xs t))⁻¹ ^ (V.l ^ s)) ^ j)
          (∑ j ∈ Finset.range (V.l ^ d - 1), (1 : C) ^ j) :=
        Cg.sum _ fun j _ => Cg.pow (hKint t ht) ge_one_lemma_5 hK1 j
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hs
      rw [cast_q] at hs
      have h2 : Cg V δ (-((V.l : C) ^ d - 1)) 1 := by
        unfold Cg
        rw [show -((V.l : C) ^ d - 1) - 1 = -((V.l : C) ^ d) by ring]
        exact ge_neg_lemma_4 (ge_mono_lemma_3 ge_l_pow_d hδ1)
      exact (Cg.neg hs).trans h2
    have h3 := Cg.prod (TT d) (fun t ht => hfac_int t ht) (fun _ _ => ge_one_lemma_5) hone
    rwa [Finset.prod_const_one] at h3
  · set t0 : ZMod d × ZMod d := (b, a + (s : ZMod d)) with ht0def
    have ht0 : t0 ∈ TT d := by simp [TT, t0, hb]
    have hu := hunit t0 ht0
    have hq : ∀ c, Cg V δ ((em c (xs t0)) ^ (V.l ^ d - 1)) 1 := by
      intro c
      have h1 := frob_cg em hint (xs t0) (hfrob t0) c d
      rw [ZMod.natCast_self, add_zero] at h1
      have hpos : 1 ≤ V.l ^ d := Nat.one_le_pow _ _ V.l_prime.pos
      have e : (em c (xs t0)) ^ (V.l ^ d) - em c (xs t0) =
          em c (xs t0) * ((em c (xs t0)) ^ (V.l ^ d - 1) - 1) := by
        conv_lhs => rw [show V.l ^ d = (V.l ^ d - 1) + 1 by omega, pow_succ]
        ring
      unfold Cg at h1 ⊢
      rw [e] at h1
      exact ge_of_unit_mul (hu c) h1
    obtain ⟨r, hr⟩ : ∃ r : C, em b (xs t0) * (em (a + (s : ZMod d)) (xs t0))⁻¹ = r := ⟨_, rfl⟩
    have hKt : Cg V δ (em b (xs t0) * (em a (xs t0))⁻¹ ^ (V.l ^ s)) r := by
      rw [← hr]
      exact hK t0 ht0
    have hrn : Cg V δ (r ^ (V.l ^ d - 1)) 1 := by
      rw [← hr, mul_pow, inv_pow]
      have h2 : Cg V δ ((em (a + (s : ZMod d)) (xs t0)) ^ (V.l ^ d - 1))⁻¹ (1 : C)⁻¹ :=
        Cg.inv (v_pow (hu _) _) (by rw [AddValuation.map_one]) (hq (a + s))
      rw [inv_one] at h2
      have h3 := Cg.mul (ge0_pow_lemma_8 (hint _ _) _) ge_one_lemma_5 (hq b) h2
      rwa [mul_one] at h3
    have hne := ne_zero_of_v (hu (a + (s : ZMod d)))
    have hr1 : V.v (r - 1) = 0 := by
      have e : r - 1 = (em b (xs t0) - em (a + (s : ZMod d)) (xs t0)) * (em (a + (s : ZMod d)) (xs t0))⁻¹ := by
        rw [← hr, sub_mul, mul_inv_cancel₀ hne]
      rw [e, AddValuation.map_mul, hsep t0 hb, v_inv (hu _), add_zero]
    have hrint : V.Ge 0 r := valuation_nonneg_of_zero (by rw [← hr, AddValuation.map_mul, hu b, v_inv (hu _), add_zero])
    have hgs : V.Ge δ (∑ j ∈ Finset.range (V.l ^ d - 1), r ^ j) := by
      have h1 : V.Ge δ ((∑ j ∈ Finset.range (V.l ^ d - 1), r ^ j) * (r - 1)) := by
        rw [geom_sum_mul]
        exact hrn
      exact ge_of_mul_unit hr1 h1
    have hsum := Cg.sum (Finset.range (V.l ^ d - 1)) fun j _ => Cg.pow (hKint t0 ht0) hrint hKt j
    have hfac0 : V.Ge δ (fac V em xs a b s t0) := by
      have h3 := ge_add_lemma hsum hgs
      rw [sub_add_cancel] at h3
      exact ge_neg_lemma_4 h3
    unfold Cg
    rw [sub_zero, ← Finset.mul_prod_erase (TT d) (fun t => fac V em xs a b s t) ht0]
    exact valuation_ge_mul_of_nonneg hfac0 (ge_prod _ fun t ht => hfac_int t (Finset.mem_of_mem_erase ht))
end IndAr
end Formalism.L2.FormalSeriesBounds
end
end
section
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
namespace IndAr
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {d : ℕ} [NeZero d]
theorem ind_gen (em : ZMod d → O →+* C) (hint : ∀ a x, V.Ge 0 (em a x))
    (hfr : ∀ a x, V.MM (em (a + 1) x - em a x ^ V.l))
    (hsp : ∀ a a' : ZMod d, a ≠ a' → ∃ x, V.v (em a x - em a' x) = 0)
    (N : Type) (ty : N → ZMod d) (M : Set (ℕ → N → C))
    (h1 : 1 ∈ M) (hadd : ∀ m m', m ∈ M → m' ∈ M → m + m' ∈ M) (hneg : ∀ m, m ∈ M → -m ∈ M)
    (hmul : ∀ m m', m ∈ M → m' ∈ M → m * m' ∈ M)
    (hteich : ∀ c : C, V.Ge 0 c → (fun s (_ : N) => c ^ (V.l ^ s)) ∈ M)
    (hact : ∀ α : O, (fun (_ : ℕ) n => em (ty n) α) ∈ M)
    (hlim : ∀ (m : ℕ → ℕ → N → C) (m' : ℕ → N → C), (∀ k, m k ∈ M) → VLim V m m' → m' ∈ M)
    (a : ZMod d) : (fun (s : ℕ) (n : N) => if ty n = a + (s : ZMod d) then (1 : C) else 0) ∈ M := by
  have hsp' : ∀ t : ZMod d × ZMod d, ∃ x : O, t.1 ≠ t.2 → V.v (em t.1 x - em t.2 x) = 0 := by
    intro t
    by_cases h : t.1 = t.2
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨x, hx⟩ := hsp t.1 t.2 h
      exact ⟨x, fun _ => hx⟩
  choose xs hxs using hsp'
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := exists_ge_of_mm_fin
    (fun q : (ZMod d × ZMod d) × ZMod d => em (q.2 + 1) (xs q.1) - em q.2 (xs q.1) ^ V.l)
    (fun q => hfr _ _)
  have hfrob : ∀ t b, V.Ge δ (em (b + 1) (xs t) - em b (xs t) ^ V.l) := fun t b => hδ (t, b)
  have h0 : (0 : ℕ → N → C) ∈ M := by
    have h2 := hadd 1 (-1) h1 (hneg 1 h1)
    rwa [add_neg_cancel] at h2
  have hpowM : ∀ m, m ∈ M → ∀ j : ℕ, m ^ j ∈ M := by
    intro m hm j
    induction j with
    | zero =>
      rw [pow_zero]
      exact h1
    | succ j ih =>
      rw [pow_succ]
      exact hmul _ _ ih hm
  have hsumM : ∀ (s : Finset ℕ) (f : ℕ → ℕ → N → C), (∀ j ∈ s, f j ∈ M) → (∑ j ∈ s, f j) ∈ M := by
    intro s f
    refine Finset.induction_on s ?_ ?_
    · intro _
      rw [Finset.sum_empty]
      exact h0
    · intro j s hj ih hf
      rw [Finset.sum_insert hj]
      exact hadd _ _ (hf j (Finset.mem_insert_self j s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hprodM : ∀ (s : Finset (ZMod d × ZMod d)) (f : ZMod d × ZMod d → ℕ → N → C),
      (∀ i ∈ s, f i ∈ M) → (∏ i ∈ s, f i) ∈ M := by
    intro s f
    refine Finset.induction_on s ?_ ?_
    · intro _
      rw [Finset.prod_empty]
      exact h1
    · intro j s hj ih hf
      rw [Finset.prod_insert hj]
      exact hmul _ _ (hf j (Finset.mem_insert_self j s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  let mfac : ZMod d × ZMod d → ℕ → N → C := fun t s n => fac V em xs a (ty n) s t
  have hmfac : ∀ t ∈ TT d, mfac t ∈ M := by
    intro t ht
    have ht' : t.1 ≠ t.2 := (Finset.mem_filter.1 ht).2
    have hu : V.v (em a (xs t)) = 0 := units_of_sep em hint (xs t) hδ0 (hfrob t) t.1 t.2 (hxs t ht') a
    have e : mfac t = -(∑ j ∈ Finset.range (V.l ^ d - 1),
        ((fun (_ : ℕ) (n : N) => em (ty n) (xs t)) *
          (fun (s : ℕ) (_ : N) => ((em a (xs t))⁻¹) ^ (V.l ^ s))) ^ j) := by
      funext s n
      simp only [mfac, fac, Pi.neg_apply, Finset.sum_apply, Pi.pow_apply, Pi.mul_apply]
    rw [e]
    apply hneg
    apply hsumM
    intro j _
    apply hpowM
    exact hmul _ _ (hact _) (hteich _ (valuation_nonneg_of_zero (v_inv hu)))
  let P : ℕ → N → C := ∏ t ∈ TT d, mfac t
  have hP : P ∈ M := hprodM (TT d) mfac hmfac
  have hPsn : ∀ s n, P s n = ∏ t ∈ TT d, fac V em xs a (ty n) s t := by
    intro s n
    simp only [P, mfac, Finset.prod_apply]
  refine hlim (fun k => P ^ (V.l ^ k)) _ (fun k => hpowM P hP _) ?_
  intro K s n
  obtain ⟨hint0, hcg⟩ := entry_cg em hint xs hδ0 hδ1 hfrob hxs a (ty n) s
  have hε : (if ty n = a + (s : ZMod d) then (1 : C) else 0) = 0 ∨
      (if ty n = a + (s : ZMod d) then (1 : C) else 0) = 1 := by
    split_ifs <;> simp
  obtain ⟨k0, hk0⟩ := tendsto_pow_lk hδ0 hint0 hε hcg K
  refine ⟨k0, fun k hk => ?_⟩
  simp only [Pi.pow_apply]
  rw [hPsn]
  exact hk0 k hk
end IndAr
end Formalism.L2.FormalSeriesBounds
end
end
section
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
theorem ptAvgSelf_of (hAct : OActSelfSt) (hLim : LimSelfSt) : PTAvgSelfSt := by
  intro C _ _ V O _ _ dd Y d _ I0 _ p g a x hx hx0
  set X := Y.rawSelf p with hX
  let M : Set (ℕ → I0 ⊕ I0 → C) := {m | ∀ y ∈ X.TySet V g, m * y ∈ X.TySet V g}
  have hAdd := addCvSelf_holds C V O dd Y d I0 p
  have h1 : (1 : ℕ → I0 ⊕ I0 → C) ∈ M := fun y hy => by rwa [one_mul]
  have hadd : ∀ m m', m ∈ M → m' ∈ M → m + m' ∈ M := fun m m' hm hm' y hy => by
    rw [add_mul]; exact X.add_mem V g hAdd (fun g c x => Y.rawSelf_u_integral p g c x) _ _ (hm y hy) (hm' y hy)
  have hneg : ∀ m, m ∈ M → -m ∈ M := fun m hm y hy => by
    rw [neg_mul]; exact X.neg_mem V g Y.l_odd _ (hm y hy)
  have hmul : ∀ m m', m ∈ M → m' ∈ M → m * m' ∈ M := fun m m' hm hm' y hy => by
    rw [mul_assoc]; exact hm _ (hm' y hy)
  have hteich : ∀ c : C, V.Ge 0 c → (fun s (_ : I0 ⊕ I0) => c ^ (V.l ^ s)) ∈ M := fun c hc y hy =>
    X.teich_mem V g c hc y hy
  have hact : ∀ α : O, (fun (_ : ℕ) n => p.em (X.tyC g n) α) ∈ M := fun α y hy =>
    hAct C V O dd Y d I0 p g α y hy
  have hlim : ∀ (m : ℕ → ℕ → I0 ⊕ I0 → C) (m' : ℕ → I0 ⊕ I0 → C), (∀ k, m k ∈ M) → VLim V m m' → m' ∈ M :=
    fun m m' hm hmm' y hy => hLim C V O dd Y d I0 p g (fun k => m k * y) (m' * y) (fun k => hm k y hy) (hmm'.mul_right y)
  have hI := IndAr.ind_gen p.em p.em_int p.em_frob p.em_sep (I0 ⊕ I0) (X.tyC g) M h1 hadd hneg hmul hteich hact hlim a
  refine ⟨_, hI x hx, ?_, ?_⟩
  · funext n
    simp only [Pi.mul_apply, Nat.cast_zero, add_zero]
    by_cases hn : X.tyC g n = a
    · rw [if_pos hn, one_mul]
    · rw [if_neg hn, zero_mul, hx0 n hn]
  · intro i n hn
    simp only [Pi.mul_apply]
    rw [if_neg hn, zero_mul]
end Formalism.L2.FormalSeriesBounds
end
end
section
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
theorem ptSelf_of_act (hEx : PTExSelfSt) (hAct : OActSelfSt) (hLim : LimSelfSt) (hStab : HStabSelfSt) : PTSelfSt :=
  ptSelf_of hEx (ptAvgSelf_of hAct hLim) hStab
end Formalism.L2.FormalSeriesBounds
end
end
section
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
theorem ptSelf_of_start (hS : AllStartSelfSt) (hAct : OActSelfSt) (hStab : HStabSelfSt) : PTSelfSt :=
  ptSelf_of_act (ptExSelf_of_start hS) hAct limSelf_holds hStab
end Formalism.L2.FormalSeriesBounds
end
end
section
namespace Formalism.L2.FormalSeriesBounds
theorem ptSelf_of_start2 (hS : AllStartSelfSt) : PTSelfSt :=
  ptSelf_of_start hS OActSelf.oActSelf_holds hStabSelf_holds
end Formalism.L2.FormalSeriesBounds
end
section
namespace Formalism.L2.FormalSeriesBounds
theorem ptSelf_of_eig (hE : RowTiePKey.KeyEigSt) : PTSelfSt :=
  ptSelf_of_start2 (allStartSelf_of_eig hE)
end Formalism.L2.FormalSeriesBounds
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
theorem solution : PTSelfSt := by
  exact ptSelf_of_eig RowTiePKey.keyEig_holds
