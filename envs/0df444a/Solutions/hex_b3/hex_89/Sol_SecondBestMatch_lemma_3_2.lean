-- Prove2me | solution 1 for SecondBestMatch.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:05:13.120468+00:00
-- url     : https://prove2.me/submissions/df17bf28-19af-479e-91c9-cdd09850af0d

import Mathlib
import Definitions.hex_67.hex_7c.Def_MatchingGFT_TightE_Market
import Definitions.hex_55.hex_89.Def_SecondBestMatch_atoms
import Definitions.hex_7c.hex_af.Def_SecondBestMatch_IsFiniteSupportLaw
import Definitions.hex_1c.hex_7d.Def_SecondBestMatch_IsUnitMarket
import Definitions.hex_63.hex_48.Def_SecondBestMatch_IsFiniteSupportMarket
import Definitions.hex_06.hex_8b.Def_SecondBestMatch_IsSupportProfile
import Definitions.hex_d6.hex_e3.Def_SecondBestMatch_IsAdmissible
import Definitions.hex_ee.hex_5e.Def_SecondBestMatch_IsBIC
import Definitions.hex_1b.hex_9d.Def_SecondBestMatch_IsInterimIR
import Definitions.hex_37.hex_b1.Def_SecondBestMatch_IsExAnteWBB
import Definitions.hex_1b.hex_b4.Def_SecondBestMatch_InPolytope
import Definitions.hex_7d.hex_97.Def_SecondBestMatch_virtGFT
import Definitions.hex_64.hex_1e.Def_SecondBestMatch_LibFB
import Theorems.hex_ce.hex_c9.Thm_SecondBestMatch_finiteSupport_ae_integrable

open MeasureTheory Set Finset MatchingGFT.TightE

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace SecondBestMatch.L32Aux

noncomputable section

def Ub (a x : ℕ → ℝ) (k : ℕ) : ℝ := ∑ h ∈ range k, (a (h + 1) - a h) * x h

def wU (a x : ℕ → ℝ) (k : ℕ) (v : ℝ) : ℝ := (v - a k) * x k + Ub a x k

def Tail (f : ℕ → ℝ) (L h : ℕ) : ℝ := ∑ j ∈ range L, if h < j then f j else 0

def MonoL (a : ℕ → ℝ) (L : ℕ) : Prop := ∀ i j, i ≤ j → j < L → a i ≤ a j

theorem Ub_zero (a x : ℕ → ℝ) : Ub a x 0 = 0 := by simp [Ub]

theorem Ub_succ (a x : ℕ → ℝ) (k : ℕ) : Ub a x (k + 1) = Ub a x k + (a (k + 1) - a k) * x k := by
  simp [Ub, sum_range_succ]

theorem wU_succ (a x : ℕ → ℝ) (k : ℕ) (v : ℝ) :
    wU a x (k + 1) v - wU a x k v = (v - a (k + 1)) * (x (k + 1) - x k) := by
  simp only [wU, Ub_succ]; ring

theorem Ub_nonneg {a x : ℕ → ℝ} {L : ℕ} (ha : MonoL a L) (hx : ∀ k, k < L → 0 ≤ x k) {k : ℕ}
    (hk : k < L) : 0 ≤ Ub a x k := by
  unfold Ub
  refine sum_nonneg fun h hh => ?_
  rw [Finset.mem_range] at hh
  exact mul_nonneg (sub_nonneg.2 (ha _ _ (Nat.le_succ h) (by omega))) (hx h (by omega))

theorem Ub_le {a x : ℕ → ℝ} {L : ℕ} (ha : MonoL a L) (hxm : MonoL x L)
    (hx : ∀ k, k < L → 0 ≤ x k) : ∀ k, k < L → Ub a x k ≤ (a k - a 0) * x k := by
  intro k
  induction k with
  | zero => intro _; simp [Ub_zero]
  | succ k ih =>
    intro hk
    rw [Ub_succ]
    have h1 := ih (by omega)
    have h2 : (a (k+1) - a 0) * x k ≤ (a (k+1) - a 0) * x (k+1) :=
      mul_le_mul_of_nonneg_left (hxm _ _ (Nat.le_succ k) hk)
        (sub_nonneg.2 (ha _ _ (Nat.zero_le _) hk))
    nlinarith [h1, h2]

theorem wU_le_up {a x : ℕ → ℝ} {L : ℕ} (ha : MonoL a L) (hxm : MonoL x L) {j k : ℕ} {v : ℝ}
    (hjk : j ≤ k) (hk : k < L) (hv : a k ≤ v) : wU a x j v ≤ wU a x k v := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hjk ih =>
    have h1 := ih (by omega) (le_trans (ha _ _ (Nat.le_succ k) hk) hv)
    have h2 := wU_succ a x k v
    have h3 : 0 ≤ (v - a (k + 1)) * (x (k + 1) - x k) :=
      mul_nonneg (sub_nonneg.2 hv) (sub_nonneg.2 (hxm _ _ (Nat.le_succ k) hk))
    linarith

theorem wU_le_down {a x : ℕ → ℝ} {L : ℕ} (ha : MonoL a L) (hxm : MonoL x L) {j k : ℕ} {v : ℝ}
    (hkj : k ≤ j) (hj : j < L) (hv : k + 1 < L → v ≤ a (k + 1)) :
    wU a x j v ≤ wU a x k v := by
  induction j, hkj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hkj ih =>
    have h1 := ih (by omega)
    have h2 := wU_succ a x j v
    have h3 : (v - a (j + 1)) * (x (j + 1) - x j) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (le_trans (hv (by omega)) (ha _ _ (by omega) hj)))
        (sub_nonneg.2 (hxm _ _ (Nat.le_succ j) hj))
    linarith

theorem wU_nonneg {a x : ℕ → ℝ} {L : ℕ} (ha : MonoL a L) (hx : ∀ k, k < L → 0 ≤ x k) {k : ℕ}
    {v : ℝ} (hk : k < L) (hv : a k ≤ v) : 0 ≤ wU a x k v :=
  add_nonneg (mul_nonneg (sub_nonneg.2 hv) (hx k hk)) (Ub_nonneg ha hx hk)

theorem wU_nonpos {a x : ℕ → ℝ} {L : ℕ} (ha : MonoL a L) (hxm : MonoL x L)
    (hx : ∀ k, k < L → 0 ≤ x k) {k : ℕ} {v : ℝ} (hk : k < L) (hv : v ≤ a 0) :
    wU a x k v ≤ 0 := by
  have h1 := Ub_le ha hxm hx k hk
  have h0 := hx k hk
  unfold wU
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hv) h0]

theorem Ub_le_U {a x U : ℕ → ℝ} {L : ℕ} (h0 : 0 < L → 0 ≤ U 0)
    (hU : ∀ h, h + 1 < L → U h + (a (h + 1) - a h) * x h ≤ U (h + 1)) :
    ∀ k, k < L → Ub a x k ≤ U k := by
  intro k
  induction k with
  | zero => intro hk; rw [Ub_zero]; exact h0 hk
  | succ k ih =>
    intro hk; rw [Ub_succ]; have := ih (by omega); have := hU k hk; linarith

theorem Tail_self (f : ℕ → ℝ) (L : ℕ) : Tail f L L = 0 := by
  unfold Tail
  refine sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  simp [show ¬ L < j by omega]

theorem Tail_succ (f : ℕ → ℝ) (L h : ℕ) :
    Tail f (L + 1) h = Tail f L h + if h < L then f L else 0 := by
  simp [Tail, sum_range_succ]

theorem sum_Ub (a x f : ℕ → ℝ) (L : ℕ) :
    ∑ k ∈ range L, f k * Ub a x k = ∑ h ∈ range L, (a (h + 1) - a h) * x h * Tail f L h := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih]
    simp only [Tail_succ, mul_add, sum_add_distrib]
    rw [sum_range_succ (fun h => (a (h + 1) - a h) * x h * Tail f L h), Tail_self, mul_zero,
      add_zero]
    have : ∑ h ∈ range (L + 1), (a (h + 1) - a h) * x h * (if h < L then f L else 0) =
        f L * Ub a x L := by
      rw [sum_range_succ]
      simp only [lt_irrefl, if_false, mul_zero, add_zero]
      unfold Ub
      rw [mul_sum]
      refine sum_congr rfl fun h hh => ?_
      rw [Finset.mem_range] at hh
      simp only [hh, if_true]
      ring
    rw [this]

theorem rev_id (a x f : ℕ → ℝ) (L : ℕ) :
    ∑ k ∈ range L, f k * (a k * x k - Ub a x k) =
      ∑ k ∈ range L, (f k * a k - (a (k + 1) - a k) * Tail f L k) * x k := by
  have h1 : ∀ k, f k * (a k * x k - Ub a x k) = f k * a k * x k - f k * Ub a x k :=
    fun k => by ring
  have h2 : ∀ k, (f k * a k - (a (k + 1) - a k) * Tail f L k) * x k =
      f k * a k * x k - (a (k + 1) - a k) * x k * Tail f L k := fun k => by ring
  simp only [h1, h2, sum_sub_distrib, sum_Ub]

/-! enumeration of a finite set of reals -/

def en (T : Finset ℝ) (k : ℕ) : ℝ := if h : k < T.card then T.orderEmbOfFin rfl ⟨k, h⟩ else 0

theorem en_mem (T : Finset ℝ) {k : ℕ} (hk : k < T.card) : en T k ∈ T := by
  rw [en, dif_pos hk]; exact T.orderEmbOfFin_mem rfl _

theorem en_lt (T : Finset ℝ) {i j : ℕ} (hij : i < j) (hj : j < T.card) : en T i < en T j := by
  rw [en, en, dif_pos (lt_trans hij hj), dif_pos hj]
  exact (T.orderEmbOfFin rfl).strictMono (show (⟨i, lt_trans hij hj⟩ : Fin T.card) < ⟨j, hj⟩ from hij)

theorem en_le (T : Finset ℝ) {i j : ℕ} (hij : i ≤ j) (hj : j < T.card) : en T i ≤ en T j := by
  rcases hij.lt_or_eq with h | h
  · exact (en_lt T h hj).le
  · rw [h]

theorem en_mono (T : Finset ℝ) : MonoL (en T) T.card := fun i j hij hj => en_le T hij hj

theorem en_surj (T : Finset ℝ) {a : ℝ} (ha : a ∈ T) : ∃ k, k < T.card ∧ en T k = a := by
  have : a ∈ Set.range (T.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact ha
  obtain ⟨⟨k, hk⟩, hka⟩ := this
  exact ⟨k, hk, by rw [en, dif_pos hk]; exact hka⟩

theorem sum_en (T : Finset ℝ) (F : ℝ → ℝ) :
    ∑ a ∈ T, F a = ∑ k ∈ range T.card, F (en T k) := by
  conv_lhs => rw [← T.map_orderEmbOfFin_univ rfl]
  rw [sum_map, sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [en, dif_pos i.2]; rfl

def NN (T : Finset ℝ) (v : ℝ) : ℕ := ((range T.card).filter fun k => en T k ≤ v).card

theorem NN_le (T : Finset ℝ) (v : ℝ) : NN T v ≤ T.card :=
  (card_filter_le _ _).trans (card_range _).le

theorem NN_eq (T : Finset ℝ) {k : ℕ} {v : ℝ} (hk : k < T.card) (h1 : en T k ≤ v)
    (h2 : k + 1 < T.card → v < en T (k + 1)) : NN T v = k + 1 := by
  unfold NN
  rw [show ((range T.card).filter fun j => en T j ≤ v) = range (k + 1) from ?_, card_range]
  ext j; simp only [mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hj, hjv⟩
    by_contra hc
    have := h2 (by omega)
    have := en_le T (show k + 1 ≤ j by omega) hj
    linarith
  · intro hj; exact ⟨by omega, le_trans (en_le T (by omega) hk) h1⟩

theorem NN_zero (T : Finset ℝ) {v : ℝ} (h : 0 < T.card → v < en T 0) : NN T v = 0 := by
  unfold NN; rw [card_eq_zero, filter_eq_empty_iff]
  intro j hj; rw [Finset.mem_range] at hj
  have := h (by omega); have := en_le T (Nat.zero_le j) hj; linarith

theorem NN_en (T : Finset ℝ) {k : ℕ} (hk : k < T.card) : NN T (en T k) = k + 1 :=
  NN_eq T hk le_rfl (fun h => en_lt T (Nat.lt_succ_self k) h)

theorem NN_cases (T : Finset ℝ) (v : ℝ) : (NN T v = 0 ∧ (0 < T.card → v < en T 0)) ∨
    ∃ k, k < T.card ∧ NN T v = k + 1 ∧ en T k ≤ v ∧ (k + 1 < T.card → v < en T (k + 1)) := by
  classical
  by_cases h : 0 < T.card ∧ en T 0 ≤ v
  · right
    let P : ℕ → Prop := fun k => en T k ≤ v
    have hkle : Nat.findGreatest P (T.card - 1) ≤ T.card - 1 := Nat.findGreatest_le _
    have hPk : P (Nat.findGreatest P (T.card - 1)) :=
      Nat.findGreatest_spec (P := P) (m := 0) (Nat.zero_le _) h.2
    have hk : Nat.findGreatest P (T.card - 1) < T.card := by omega
    have h2 : Nat.findGreatest P (T.card - 1) + 1 < T.card →
        v < en T (Nat.findGreatest P (T.card - 1) + 1) := by
      intro hk1
      have := Nat.findGreatest_is_greatest (P := P) (n := T.card - 1)
        (k := Nat.findGreatest P (T.card - 1) + 1) (Nat.lt_succ_self _) (by omega)
      simpa [P, not_le] using this
    exact ⟨_, hk, NN_eq T hk hPk h2, hPk, h2⟩
  · left
    have h' : 0 < T.card → v < en T 0 := fun hc => lt_of_not_ge (fun hh => h ⟨hc, hh⟩)
    exact ⟨NN_zero T h', h'⟩

theorem NN_mono (T : Finset ℝ) : Monotone (NN T) := fun v v' hvv' =>
  card_le_card (fun j hj => by
    simp only [mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.trans hvv'⟩)

theorem measurable_NN (T : Finset ℝ) : Measurable (NN T) := by
  refine measurable_to_countable' fun n => ?_
  refine Set.OrdConnected.measurableSet ⟨fun x hx y hy z hz => ?_⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx hy ⊢
  exact le_antisymm (hy ▸ NN_mono T hz.2) (hx ▸ NN_mono T hz.1)

end

end SecondBestMatch.L32Aux
namespace SecondBestMatch.L32Aux

theorem int1D (μ : Measure ℝ) [IsFiniteMeasure μ] (s : Finset ℝ) (hs : μ (↑s : Set ℝ)ᶜ = 0)
    (g : ℝ → ℝ) : ∫ x, g x ∂μ = ∑ a ∈ s, μ.real {a} * g a := by
  have hae : ∀ᵐ x ∂μ, x ∈ (↑s : Set ℝ) := ae_iff.2 hs
  conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem hae]
  rw [setIntegral_finset s]
  · simp [smul_eq_mul]
  · have : (↑s : Set ℝ) = ⋃ a ∈ s, ({a} : Set ℝ) := by ext; simp
    rw [this, integrableOn_finset_iUnion]
    exact fun a _ => integrableOn_singleton

theorem atoms_fin (μ : Measure ℝ) (hfs : IsFiniteSupportLaw μ) :
    ∃ s : Finset ℝ, (↑s : Set ℝ) = atoms μ ∧ μ (↑s : Set ℝ)ᶜ = 0 := by
  classical
  obtain ⟨s0, hs0⟩ := hfs
  refine ⟨s0.filter (fun x => 0 < μ {x}), ?_, ?_⟩
  · ext x
    simp only [coe_filter, Set.mem_ofPred_eq, atoms]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      by_contra hx
      have : μ {x} ≤ μ (↑s0 : Set ℝ)ᶜ := measure_mono (by simpa using hx)
      rw [hs0] at this
      exact absurd h (not_lt.2 this)
  · have hsub : ((↑(s0.filter fun x => 0 < μ {x}) : Set ℝ))ᶜ ⊆
        (↑s0 : Set ℝ)ᶜ ∪ ⋃ x ∈ (↑(s0.filter (fun x => ¬ 0 < μ {x})) : Set ℝ), {x} := by
      intro y hy
      by_cases hy0 : y ∈ s0
      · right
        simp only [Set.mem_iUnion, coe_filter, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨y, ⟨hy0, ?_⟩, rfl⟩
        intro h; exact hy (by simp [hy0, h])
      · left; exact hy0
    refine measure_mono_null hsub (measure_union_null hs0 ?_)
    refine (measure_biUnion_null_iff (s0.filter _).countable_toSet).2 fun x hx => ?_
    simp only [coe_filter, Set.mem_ofPred_eq] at hx
    exact le_antisymm (not_lt.1 hx.2) zero_le

theorem atom_unit (μ : Measure ℝ) [IsProbabilityMeasure μ] (hu : μ (Icc 0 1) = 1) {x : ℝ}
    (hx : x ∈ atoms μ) : x ∈ Icc (0 : ℝ) 1 := by
  by_contra h
  have h1 : μ (Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [measure_compl measurableSet_Icc (measure_ne_top _ _), hu, measure_univ]; simp
  have : μ {x} ≤ μ (Icc (0 : ℝ) 1)ᶜ := measure_mono (by simpa using h)
  rw [h1] at this
  exact absurd hx (by simp only [atoms, Set.mem_ofPred_eq, not_lt]; exact this)

theorem real_Ioi (μ : Measure ℝ) [IsFiniteMeasure μ] (s : Finset ℝ) (hs : μ (↑s : Set ℝ)ᶜ = 0)
    (b : ℝ) : μ.real (Ioi b) = ∑ a ∈ s, if b < a then μ.real {a} else 0 := by
  have := int1D μ s hs ((Ioi b).indicator 1)
  rw [integral_indicator_one measurableSet_Ioi] at this
  rw [this]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : b < a
  · simp [ha]
  · simp [ha]

theorem real_Iio (μ : Measure ℝ) [IsFiniteMeasure μ] (s : Finset ℝ) (hs : μ (↑s : Set ℝ)ᶜ = 0)
    (b : ℝ) : μ.real (Iio b) = ∑ a ∈ s, if a < b then μ.real {a} else 0 := by
  have := int1D μ s hs ((Iio b).indicator 1)
  rw [integral_indicator_one measurableSet_Iio] at this
  rw [this]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : a < b
  · simp [ha]
  · simp [ha]

variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]

theorem mpB (m : Market B S) (hm : m.IsValid) (i : B) :
    MeasurePreserving (fun p : Profile B S × ℝ => updateBuyer p.1 i p.2)
      ((typeMeasure m).prod (m.buyerLaw i)) (typeMeasure m) := by
  haveI : ∀ i, IsProbabilityMeasure (m.buyerLaw i) := fun i => (hm.buyerLaw_valid i).1
  haveI : ∀ j, IsProbabilityMeasure (m.sellerLaw j) := fun j => (hm.sellerLaw_valid j).1
  unfold typeMeasure buyerMeasure sellerMeasure
  have h1 := measurePreserving_prodAssoc (Measure.pi m.buyerLaw) (Measure.pi m.sellerLaw)
    (m.buyerLaw i)
  have h2 := (MeasurePreserving.id (Measure.pi m.buyerLaw)).prod
    (Measure.measurePreserving_swap (μ := Measure.pi m.sellerLaw) (ν := m.buyerLaw i))
  have h3 := MeasurePreserving.symm _ (measurePreserving_prodAssoc (Measure.pi m.buyerLaw)
    (m.buyerLaw i) (Measure.pi m.sellerLaw))
  have h4 := (WBB.AuxW.mp_update m.buyerLaw i).prod
    (MeasurePreserving.id (Measure.pi m.sellerLaw))
  have := h4.comp (h3.comp (h2.comp h1))
  convert this using 1
  funext ⟨⟨v, c⟩, x⟩
  rfl

theorem mpS (m : Market B S) (hm : m.IsValid) (j : S) :
    MeasurePreserving (fun p : Profile B S × ℝ => updateSeller p.1 j p.2)
      ((typeMeasure m).prod (m.sellerLaw j)) (typeMeasure m) := by
  haveI : ∀ i, IsProbabilityMeasure (m.buyerLaw i) := fun i => (hm.buyerLaw_valid i).1
  haveI : ∀ j, IsProbabilityMeasure (m.sellerLaw j) := fun j => (hm.sellerLaw_valid j).1
  unfold typeMeasure buyerMeasure sellerMeasure
  have h1 := measurePreserving_prodAssoc (Measure.pi m.buyerLaw) (Measure.pi m.sellerLaw)
    (m.sellerLaw j)
  have h2 := (MeasurePreserving.id (Measure.pi m.buyerLaw)).prod
    (WBB.AuxW.mp_update m.sellerLaw j)
  have := h2.comp h1
  convert this using 1
  funext ⟨⟨v, c⟩, x⟩
  rfl

theorem decompB (m : Market B S) (hm : m.IsValid)
    (hint : ∀ f : Profile B S → ℝ, Integrable f (typeMeasure m)) (i : B) (s : Finset ℝ)
    (hs : m.buyerLaw i (↑s : Set ℝ)ᶜ = 0) (h : Profile B S → ℝ) :
    ∫ t, h t ∂typeMeasure m =
      ∑ a ∈ s, (m.buyerLaw i).real {a} * ∫ t, h (updateBuyer t i a) ∂typeMeasure m := by
  haveI : IsProbabilityMeasure (m.buyerLaw i) := (hm.buyerLaw_valid i).1
  haveI := Meas.typeMeasure_isProb m hm
  have hmp := mpB m hm i
  have hh := hint h
  have hf' : Integrable (fun p : Profile B S × ℝ => h (updateBuyer p.1 i p.2))
      ((typeMeasure m).prod (m.buyerLaw i)) := by
    have := hh; rw [← hmp.map_eq] at this; exact this.comp_measurable hmp.measurable
  conv_lhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact hh.aestronglyMeasurable), integral_prod _ hf']
  simp_rw [int1D (m.buyerLaw i) s hs]
  rw [integral_finsetSum _ (fun a _ => (hint _).const_mul _)]
  exact sum_congr rfl fun a _ => integral_const_mul _ _

theorem decompS (m : Market B S) (hm : m.IsValid)
    (hint : ∀ f : Profile B S → ℝ, Integrable f (typeMeasure m)) (j : S) (s : Finset ℝ)
    (hs : m.sellerLaw j (↑s : Set ℝ)ᶜ = 0) (h : Profile B S → ℝ) :
    ∫ t, h t ∂typeMeasure m =
      ∑ a ∈ s, (m.sellerLaw j).real {a} * ∫ t, h (updateSeller t j a) ∂typeMeasure m := by
  haveI : IsProbabilityMeasure (m.sellerLaw j) := (hm.sellerLaw_valid j).1
  haveI := Meas.typeMeasure_isProb m hm
  have hmp := mpS m hm j
  have hh := hint h
  have hf' : Integrable (fun p : Profile B S × ℝ => h (updateSeller p.1 j p.2))
      ((typeMeasure m).prod (m.sellerLaw j)) := by
    have := hh; rw [← hmp.map_eq] at this; exact this.comp_measurable hmp.measurable
  conv_lhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact hh.aestronglyMeasurable), integral_prod _ hf']
  simp_rw [int1D (m.sellerLaw j) s hs]
  rw [integral_finsetSum _ (fun a _ => (hint _).const_mul _)]
  exact sum_congr rfl fun a _ => integral_const_mul _ _

end SecondBestMatch.L32Aux
namespace SecondBestMatch.L32Aux

variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]

theorem en_lt_iff (T : Finset ℝ) {k j : ℕ} (hk : k < T.card) (hj : j < T.card) :
    en T k < en T j ↔ k < j :=
  ⟨fun h => by
    by_contra hc
    exact absurd h (not_lt.2 (en_le T (not_lt.1 hc) hk)), fun h => en_lt T h hj⟩

theorem tail_conv (T : Finset ℝ) {k : ℕ} (hk : k < T.card) (F : ℕ → ℝ) :
    (∑ j ∈ range T.card, if en T k < en T j then F j else 0) = Tail F T.card k := by
  unfold Tail
  refine sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  simp only [en_lt_iff T hk hj]

theorem Tail_last (F : ℕ → ℝ) {L k : ℕ} (hk : ¬ k + 1 < L) : Tail F L k = 0 := by
  unfold Tail
  refine sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  simp [show ¬ k < j by omega]

theorem real_pos_of_atom (μ : Measure ℝ) [IsFiniteMeasure μ] {a : ℝ} (ha : a ∈ atoms μ) :
    0 < μ.real {a} := by
  rw [measureReal_def]; exact ENNReal.toReal_pos (ne_of_gt ha) (measure_ne_top _ _)

theorem phiB (μ : Measure ℝ) [IsFiniteMeasure μ] (s : Finset ℝ) (hs1 : (↑s : Set ℝ) = atoms μ)
    (hs2 : μ (↑s : Set ℝ)ᶜ = 0) {k : ℕ} (hk : k < s.card) :
    μ.real {en s k} * discVirtualValue μ (en s k) =
      μ.real {en s k} * en s k -
        (en s (k + 1) - en s k) * Tail (fun j => μ.real {en s j}) s.card k := by
  have hT : μ.real (Ioi (en s k)) = Tail (fun j => μ.real {en s j}) s.card k := by
    rw [real_Ioi μ s hs2, sum_en s (fun a => if en s k < a then μ.real {a} else 0),
      tail_conv s hk]
  have hf : 0 < μ.real {en s k} :=
    real_pos_of_atom μ (by rw [← hs1]; exact en_mem s hk)
  unfold discVirtualValue
  rw [hT]
  by_cases hk1 : k + 1 < s.card
  · have hinf : sInf (atoms μ ∩ Ioi (en s k)) = en s (k + 1) := by
      refine IsLeast.csInf_eq ⟨⟨?_, ?_⟩, ?_⟩
      · rw [← hs1]; exact en_mem s hk1
      · exact en_lt s (Nat.lt_succ_self k) hk1
      · rintro a ⟨ha1, ha2⟩
        rw [← hs1] at ha1
        obtain ⟨j, hj, rfl⟩ := en_surj s ha1
        have := (en_lt_iff s hk hj).1 ha2
        exact en_le s (by omega) hj
    rw [hinf]; field_simp
  · rw [Tail_last _ hk1]; simp

theorem mem_negimage {s : Finset ℝ} {b : ℝ} : b ∈ s.image Neg.neg ↔ -b ∈ s := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨-b, h, neg_neg b⟩

theorem sum_negimage (s : Finset ℝ) (F : ℝ → ℝ) :
    ∑ a ∈ s, F a = ∑ k ∈ range (s.image Neg.neg).card, F (-en (s.image Neg.neg) k) := by
  rw [← sum_en (s.image Neg.neg) (fun b => F (-b)),
    sum_image (fun x _ y _ h => neg_injective h)]
  simp

theorem psiS (ν : Measure ℝ) [IsFiniteMeasure ν] (s : Finset ℝ) (hs1 : (↑s : Set ℝ) = atoms ν)
    (hs2 : ν (↑s : Set ℝ)ᶜ = 0) {k : ℕ} (hk : k < (s.image Neg.neg).card) :
    ν.real {-en (s.image Neg.neg) k} * discVirtualCost ν (-en (s.image Neg.neg) k) =
      -(ν.real {-en (s.image Neg.neg) k} * en (s.image Neg.neg) k) +
        (en (s.image Neg.neg) (k + 1) - en (s.image Neg.neg) k) *
          Tail (fun j => ν.real {-en (s.image Neg.neg) j}) (s.image Neg.neg).card k := by
  have hT : ν.real (Iio (-en (s.image Neg.neg) k)) =
      Tail (fun j => ν.real {-en (s.image Neg.neg) j}) (s.image Neg.neg).card k := by
    rw [real_Iio ν s hs2,
      sum_negimage s (fun a => if a < -en (s.image Neg.neg) k then ν.real {a} else 0),
      ← tail_conv (s.image Neg.neg) hk]
    refine sum_congr rfl fun j _ => ?_
    simp only [neg_lt_neg_iff]
  have hf : 0 < ν.real {-en (s.image Neg.neg) k} :=
    real_pos_of_atom ν (by rw [← hs1]; exact mem_negimage.1 (en_mem _ hk))
  unfold discVirtualCost
  rw [hT]
  by_cases hk1 : k + 1 < (s.image Neg.neg).card
  · have hsup : sSup (atoms ν ∩ Iio (-en (s.image Neg.neg) k)) =
        -en (s.image Neg.neg) (k + 1) := by
      refine IsGreatest.csSup_eq ⟨⟨?_, ?_⟩, ?_⟩
      · rw [← hs1]; exact mem_negimage.1 (en_mem _ hk1)
      · exact neg_lt_neg (en_lt _ (Nat.lt_succ_self k) hk1)
      · rintro c ⟨hc1, hc2⟩
        rw [← hs1] at hc1
        have hc : -c ∈ s.image Neg.neg := mem_negimage.2 (by simpa using hc1)
        obtain ⟨j, hj, hjc⟩ := en_surj _ hc
        have h2 : en (s.image Neg.neg) k < en (s.image Neg.neg) j := by
          rw [hjc]; simp only [Set.mem_Iio] at hc2; linarith
        have := (en_lt_iff _ hk hj).1 h2
        have := en_le (s.image Neg.neg) (show k + 1 ≤ j by omega) hj
        linarith
    rw [hsup]; field_simp; ring
  · rw [Tail_last _ hk1]; simp

theorem supp_updB {m : Market B S} {t : Profile B S} (ht : IsSupportProfile m t) {i : B} {z : ℝ}
    (hz : z ∈ atoms (m.buyerLaw i)) : IsSupportProfile m (updateBuyer t i z) := by
  refine ⟨fun i' => ?_, fun j => by simpa [updateBuyer] using ht.2 j⟩
  by_cases h : i' = i
  · subst h; simpa [updateBuyer] using hz
  · simpa [updateBuyer, h] using ht.1 i'

theorem supp_updS {m : Market B S} {t : Profile B S} (ht : IsSupportProfile m t) {j : S} {z : ℝ}
    (hz : z ∈ atoms (m.sellerLaw j)) : IsSupportProfile m (updateSeller t j z) := by
  refine ⟨fun i => by simpa [updateSeller] using ht.1 i, fun j' => ?_⟩
  by_cases h : j' = j
  · subst h; simpa [updateSeller] using hz
  · simpa [updateSeller, h] using ht.2 j'

theorem interimB_congr (m : Market B S)
    (hae : ∀ᵐ t ∂typeMeasure m, IsSupportProfile m t ∧ InUnitCube t)
    (q q' : Profile B S → Finset (B × S) → ℝ)
    (h : ∀ t, IsSupportProfile m t → ∀ M, q t M = q' t M) (i : B) {z : ℝ}
    (hz : z ∈ atoms (m.buyerLaw i)) :
    interimBuyerService m q i z = interimBuyerService m q' i z := by
  unfold interimBuyerService
  refine integral_congr_ae ?_
  filter_upwards [hae] with t ht
  simp only [buyerService, edgeProb, h _ (supp_updB ht.1 hz)]

theorem interimS_congr (m : Market B S)
    (hae : ∀ᵐ t ∂typeMeasure m, IsSupportProfile m t ∧ InUnitCube t)
    (q q' : Profile B S → Finset (B × S) → ℝ)
    (h : ∀ t, IsSupportProfile m t → ∀ M, q t M = q' t M) (j : S) {z : ℝ}
    (hz : z ∈ atoms (m.sellerLaw j)) :
    interimSellerService m q j z = interimSellerService m q' j z := by
  unfold interimSellerService
  refine integral_congr_ae ?_
  filter_upwards [hae] with t ht
  simp only [sellerService, edgeProb, h _ (supp_updS ht.1 hz)]

theorem myersonB {e x f P : ℕ → ℝ} {L : ℕ} (hf : ∀ k, 0 ≤ f k)
    (h0 : 0 < L → 0 ≤ e 0 * x 0 - P 0)
    (hU : ∀ h, h + 1 < L → e (h + 1) * x h - P h ≤ e (h + 1) * x (h + 1) - P (h + 1)) :
    ∑ k ∈ range L, f k * P k ≤
      ∑ k ∈ range L, (f k * e k - (e (k + 1) - e k) * Tail f L k) * x k := by
  have hUb := Ub_le_U (a := e) (x := x) (U := fun k => e k * x k - P k) (L := L) h0
    (fun h hh => by have := hU h hh; beta_reduce; linarith)
  rw [← rev_id]
  refine sum_le_sum fun k hk => ?_
  rw [Finset.mem_range] at hk
  have := hUb k hk
  exact mul_le_mul_of_nonneg_left (by linarith) (hf k)

theorem myersonS {e y g R : ℕ → ℝ} {L : ℕ} (hg : ∀ k, 0 ≤ g k)
    (h0 : 0 < L → 0 ≤ R 0 + e 0 * y 0)
    (hU : ∀ h, h + 1 < L → R h + e (h + 1) * y h ≤ R (h + 1) + e (h + 1) * y (h + 1)) :
    ∑ k ∈ range L, (-(g k * e k) + (e (k + 1) - e k) * Tail g L k) * y k ≤
      ∑ k ∈ range L, g k * R k := by
  have hUb := Ub_le_U (a := e) (x := y) (U := fun k => R k + e k * y k) (L := L) h0
    (fun h hh => by have := hU h hh; beta_reduce; linarith)
  have hrev := rev_id e y g L
  have : ∑ k ∈ range L, (-(g k * e k) + (e (k + 1) - e k) * Tail g L k) * y k =
      -∑ k ∈ range L, (g k * e k - (e (k + 1) - e k) * Tail g L k) * y k := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun k _ => by ring
  rw [this, ← hrev, ← sum_neg_distrib]
  refine sum_le_sum fun k hk => ?_
  rw [Finset.mem_range] at hk
  have h1 := hUb k hk
  have h2 := mul_le_mul_of_nonneg_left (show Ub e y k - e k * y k ≤ R k by beta_reduce at h1; linarith) (hg k)
  linarith

/-! expected virtual surplus of one agent -/

theorem int_phiB (m : Market B S) (hm : m.IsValid)
    (hint : ∀ f : Profile B S → ℝ, Integrable f (typeMeasure m))
    (q : Profile B S → Finset (B × S) → ℝ) (i : B) (s : Finset ℝ)
    (hs2 : m.buyerLaw i (↑s : Set ℝ)ᶜ = 0) :
    ∫ t, discVirtualValue (m.buyerLaw i) (t.1 i) * buyerService m q t i ∂typeMeasure m =
      ∑ k ∈ range s.card, (m.buyerLaw i).real {en s k} *
        discVirtualValue (m.buyerLaw i) (en s k) * interimBuyerService m q i (en s k) := by
  rw [decompB m hm hint i s hs2, sum_en s]
  refine sum_congr rfl fun k _ => ?_
  have : ∀ t : Profile B S, (updateBuyer t i (en s k)).1 i = en s k := fun t => by
    simp [updateBuyer]
  simp only [this]
  rw [integral_const_mul, mul_assoc]
  rfl

theorem int_psiS (m : Market B S) (hm : m.IsValid)
    (hint : ∀ f : Profile B S → ℝ, Integrable f (typeMeasure m))
    (q : Profile B S → Finset (B × S) → ℝ) (j : S) (s : Finset ℝ)
    (hs2 : m.sellerLaw j (↑s : Set ℝ)ᶜ = 0) :
    ∫ t, discVirtualCost (m.sellerLaw j) (t.2 j) * sellerService m q t j ∂typeMeasure m =
      ∑ k ∈ range (s.image Neg.neg).card, (m.sellerLaw j).real {-en (s.image Neg.neg) k} *
        discVirtualCost (m.sellerLaw j) (-en (s.image Neg.neg) k) *
          interimSellerService m q j (-en (s.image Neg.neg) k) := by
  rw [decompS m hm hint j s hs2, sum_negimage s]
  refine sum_congr rfl fun k _ => ?_
  have : ∀ t : Profile B S, (updateSeller t j (-en (s.image Neg.neg) k)).2 j =
      -en (s.image Neg.neg) k := fun t => by simp [updateSeller]
  simp only [this]
  rw [integral_const_mul, mul_assoc]
  rfl

theorem virt_split (m : Market B S)
    (hint : ∀ f : Profile B S → ℝ, Integrable f (typeMeasure m))
    (q : Profile B S → Finset (B × S) → ℝ) :
    virtGFT m q = ∑ i, ∫ t, discVirtualValue (m.buyerLaw i) (t.1 i) * buyerService m q t i
        ∂typeMeasure m -
      ∑ j, ∫ t, discVirtualCost (m.sellerLaw j) (t.2 j) * sellerService m q t j
        ∂typeMeasure m := by
  rw [← integral_finsetSum _ (fun i _ => hint _), ← integral_finsetSum _ (fun j _ => hint _),
    ← integral_sub (hint _) (hint _)]
  unfold virtGFT
  congr 1; funext t
  simp only [sub_mul, sum_sub_distrib]
  congr 1
  · rw [← sum_fiberwise m.edges (fun e => e.1)
      (fun e => discVirtualValue (m.buyerLaw e.1) (t.1 e.1) * edgeProb m q t e)]
    refine sum_congr rfl fun i _ => ?_
    unfold buyerService; rw [mul_sum]
    refine sum_congr rfl fun e he => ?_
    rw [(mem_filter.1 he).2]
  · rw [← sum_fiberwise m.edges (fun e => e.2)
      (fun e => discVirtualCost (m.sellerLaw e.2) (t.2 e.2) * edgeProb m q t e)]
    refine sum_congr rfl fun j _ => ?_
    unfold sellerService; rw [mul_sum]
    refine sum_congr rfl fun e he => ?_
    rw [(mem_filter.1 he).2]

/-! clause 1 per agent -/

theorem payB_le (m : Market B S) (hm : IsUnitMarket m)
    (hae : ∀ᵐ t ∂typeMeasure m, IsSupportProfile m t ∧ InUnitCube t)
    (hint : ∀ f : Profile B S → ℝ, Integrable f (typeMeasure m))
    (q : Profile B S → Finset (B × S) → ℝ) (A : Mechanism B S) (hBIC : IsBIC m A)
    (hIR : IsInterimIR m A) (hagr : ∀ t, IsSupportProfile m t → ∀ M, A.alloc t M = q t M)
    (i : B) (s : Finset ℝ) (hs1 : (↑s : Set ℝ) = atoms (m.buyerLaw i))
    (hs2 : m.buyerLaw i (↑s : Set ℝ)ᶜ = 0) :
    ∫ t, A.pay t i ∂typeMeasure m ≤
      ∑ k ∈ range s.card, (m.buyerLaw i).real {en s k} *
        discVirtualValue (m.buyerLaw i) (en s k) * interimBuyerService m q i (en s k) := by
  haveI : IsProbabilityMeasure (m.buyerLaw i) := (hm.1.buyerLaw_valid i).1
  have hatom : ∀ k, k < s.card → en s k ∈ atoms (m.buyerLaw i) := fun k hk => by
    rw [← hs1]; exact en_mem s hk
  have hunit : ∀ k, k < s.card → en s k ∈ Icc (0 : ℝ) 1 := fun k hk =>
    atom_unit _ (hm.2.1 i) (hatom k hk)
  have hX : ∀ k, k < s.card → interimBuyerService m A.alloc i (en s k) =
      interimBuyerService m q i (en s k) := fun k hk =>
    interimB_congr m hae _ _ hagr i (hatom k hk)
  rw [decompB m hm.1 hint i s hs2 (fun t => A.pay t i), sum_en s]
  refine (myersonB (e := en s) (x := fun k => interimBuyerService m q i (en s k))
    (f := fun k => (m.buyerLaw i).real {en s k}) (P := fun k => interimPay m A i (en s k))
    (fun k => measureReal_nonneg) ?_ ?_).trans (le_of_eq ?_)
  · intro hL
    have := hIR.1 i _ (hunit 0 hL)
    rw [hX 0 hL] at this
    exact this
  · intro h hh
    have := hBIC.1 i (en s (h + 1)) (hunit _ hh) (en s h) (hunit _ (by omega))
    rw [hX h (by omega), hX (h + 1) hh] at this
    exact this
  · refine sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    beta_reduce
    rw [← phiB _ s hs1 hs2 hk]

theorem recvS_ge (m : Market B S) (hm : IsUnitMarket m)
    (hae : ∀ᵐ t ∂typeMeasure m, IsSupportProfile m t ∧ InUnitCube t)
    (hint : ∀ f : Profile B S → ℝ, Integrable f (typeMeasure m))
    (q : Profile B S → Finset (B × S) → ℝ) (A : Mechanism B S) (hBIC : IsBIC m A)
    (hIR : IsInterimIR m A) (hagr : ∀ t, IsSupportProfile m t → ∀ M, A.alloc t M = q t M)
    (j : S) (s : Finset ℝ) (hs1 : (↑s : Set ℝ) = atoms (m.sellerLaw j))
    (hs2 : m.sellerLaw j (↑s : Set ℝ)ᶜ = 0) :
    ∑ k ∈ range (s.image Neg.neg).card, (m.sellerLaw j).real {-en (s.image Neg.neg) k} *
        discVirtualCost (m.sellerLaw j) (-en (s.image Neg.neg) k) *
          interimSellerService m q j (-en (s.image Neg.neg) k) ≤
      ∫ t, A.recv t j ∂typeMeasure m := by
  haveI : IsProbabilityMeasure (m.sellerLaw j) := (hm.1.sellerLaw_valid j).1
  have hatom : ∀ k, k < (s.image Neg.neg).card →
      -en (s.image Neg.neg) k ∈ atoms (m.sellerLaw j) := fun k hk => by
    rw [← hs1]; exact mem_negimage.1 (en_mem _ hk)
  have hunit : ∀ k, k < (s.image Neg.neg).card → -en (s.image Neg.neg) k ∈ Icc (0 : ℝ) 1 :=
    fun k hk => atom_unit _ (hm.2.2 j) (hatom k hk)
  have hY : ∀ k, k < (s.image Neg.neg).card →
      interimSellerService m A.alloc j (-en (s.image Neg.neg) k) =
        interimSellerService m q j (-en (s.image Neg.neg) k) := fun k hk =>
    interimS_congr m hae _ _ hagr j (hatom k hk)
  rw [decompS m hm.1 hint j s hs2 (fun t => A.recv t j), sum_negimage s]
  refine le_trans (le_of_eq ?_) (myersonS (e := en (s.image Neg.neg))
    (y := fun k => interimSellerService m q j (-en (s.image Neg.neg) k))
    (g := fun k => (m.sellerLaw j).real {-en (s.image Neg.neg) k})
    (R := fun k => interimRecv m A j (-en (s.image Neg.neg) k))
    (fun k => measureReal_nonneg) ?_ ?_)
  · refine sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    beta_reduce
    rw [← psiS _ s hs1 hs2 hk]
  · intro hL
    have := hIR.2 j _ (hunit 0 hL)
    rw [hY 0 hL] at this
    beta_reduce; linarith
  · intro h hh
    have := hBIC.2 j (-en (s.image Neg.neg) (h + 1)) (hunit _ hh) (-en (s.image Neg.neg) h)
      (hunit _ (by omega))
    rw [hY h (by omega), hY (h + 1) hh] at this
    beta_reduce; linarith

end SecondBestMatch.L32Aux
namespace SecondBestMatch.L32Aux

variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]

noncomputable def TS (sS : S → Finset ℝ) (j : S) : Finset ℝ := (sS j).image Neg.neg

noncomputable def xB (m : Market B S) (q : Profile B S → Finset (B × S) → ℝ)
    (sB : B → Finset ℝ) (i : B) (k : ℕ) : ℝ :=
  interimBuyerService m q i (en (sB i) k)

noncomputable def yS (m : Market B S) (q : Profile B S → Finset (B × S) → ℝ)
    (sS : S → Finset ℝ) (j : S) (k : ℕ) : ℝ :=
  interimSellerService m q j (-en (TS sS j) k)

noncomputable def uu (T : Finset ℝ) (x : ℕ → ℝ) (v : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else wU (en T) x (n - 1) v

noncomputable def PB (m : Market B S) (q : Profile B S → Finset (B × S) → ℝ)
    (sB : B → Finset ℝ) (i : B) (n : ℕ) : ℝ :=
  if n = 0 then 0 else
    en (sB i) (n - 1) * xB m q sB i (n - 1) - Ub (en (sB i)) (xB m q sB i) (n - 1)

noncomputable def RS (m : Market B S) (q : Profile B S → Finset (B × S) → ℝ)
    (sS : S → Finset ℝ) (j : S) (n : ℕ) : ℝ :=
  if n = 0 then 0 else
    -(en (TS sS j) (n - 1) * yS m q sS j (n - 1)) + Ub (en (TS sS j)) (yS m q sS j) (n - 1)

noncomputable def idx (sB : B → Finset ℝ) (sS : S → Finset ℝ) (t : Profile B S) :
    (B → ℕ) × (S → ℕ) :=
  (fun i => NN (sB i) (t.1 i), fun j => NN (TS sS j) (-t.2 j))

noncomputable def dec (sB : B → Finset ℝ) (sS : S → Finset ℝ) (n : (B → ℕ) × (S → ℕ)) :
    Profile B S :=
  (fun i => en (sB i) (n.1 i - 1), fun j => -en (TS sS j) (n.2 j - 1))

def Ok (n : (B → ℕ) × (S → ℕ)) : Prop := (∀ i, n.1 i ≠ 0) ∧ (∀ j, n.2 j ≠ 0)

noncomputable def Gq (sB : B → Finset ℝ) (sS : S → Finset ℝ)
    (q : Profile B S → Finset (B × S) → ℝ) (n : (B → ℕ) × (S → ℕ)) (M : Finset (B × S)) : ℝ :=
  @ite _ (Ok n) (Classical.propDecidable _) (q (dec sB sS n) M) (if M = ∅ then 1 else 0)

theorem Gq_ok {sB : B → Finset ℝ} {sS : S → Finset ℝ} {q : Profile B S → Finset (B × S) → ℝ}
    {n : (B → ℕ) × (S → ℕ)} (h : Ok n) (M : Finset (B × S)) :
    Gq sB sS q n M = q (dec sB sS n) M := by
  unfold Gq; exact if_pos h

theorem Gq_nok {sB : B → Finset ℝ} {sS : S → Finset ℝ} {q : Profile B S → Finset (B × S) → ℝ}
    {n : (B → ℕ) × (S → ℕ)} (h : ¬ Ok n) (M : Finset (B × S)) :
    Gq sB sS q n M = if M = ∅ then 1 else 0 := by
  unfold Gq; exact if_neg h

noncomputable def mech (m : Market B S) (q : Profile B S → Finset (B × S) → ℝ)
    (sB : B → Finset ℝ) (sS : S → Finset ℝ) : Mechanism B S where
  alloc t M := Gq sB sS q (idx sB sS t) M
  pay t i := PB m q sB i (NN (sB i) (t.1 i))
  recv t j := RS m q sS j (NN (TS sS j) (-t.2 j))

theorem mem_TS {sS : S → Finset ℝ} {j : S} {b : ℝ} : b ∈ TS sS j ↔ -b ∈ sS j := mem_negimage

theorem idxB_supp {T : Finset ℝ} {a : ℝ} (ha : a ∈ T) : NN T a ≠ 0 ∧ en T (NN T a - 1) = a := by
  obtain ⟨k, hk, rfl⟩ := en_surj T ha
  rw [NN_en T hk]; exact ⟨by omega, by simp⟩

theorem idxS_supp {sS : S → Finset ℝ} {j : S} {c : ℝ} (hc : c ∈ sS j) :
    NN (TS sS j) (-c) ≠ 0 ∧ -en (TS sS j) (NN (TS sS j) (-c) - 1) = c := by
  have := idxB_supp (T := TS sS j) (a := -c) (mem_TS.2 (by simpa using hc))
  exact ⟨this.1, by rw [this.2]; simp⟩

section
variable (m : Market B S) (q : Profile B S → Finset (B × S) → ℝ) (sB : B → Finset ℝ)
  (sS : S → Finset ℝ)

theorem mech_alloc_supp (HB : ∀ i, (↑(sB i) : Set ℝ) = atoms (m.buyerLaw i))
    (HS : ∀ j, (↑(sS j) : Set ℝ) = atoms (m.sellerLaw j)) {t : Profile B S}
    (ht : IsSupportProfile m t) (M : Finset (B × S)) : (mech m q sB sS).alloc t M = q t M := by
  have hb : ∀ i, t.1 i ∈ sB i := fun i => by
    have := ht.1 i; rw [← HB i] at this; exact this
  have hs : ∀ j, t.2 j ∈ sS j := fun j => by
    have := ht.2 j; rw [← HS j] at this; exact this
  show Gq sB sS q (idx sB sS t) M = q t M
  rw [Gq_ok ⟨fun i => (idxB_supp (hb i)).1, fun j => (idxS_supp (hs j)).1⟩]
  congr 1
  refine Prod.ext ?_ ?_
  · funext i; exact (idxB_supp (hb i)).2
  · funext j; exact (idxS_supp (hs j)).2

theorem mech_allocB (HB : ∀ i, (↑(sB i) : Set ℝ) = atoms (m.buyerLaw i))
    (HS : ∀ j, (↑(sS j) : Set ℝ) = atoms (m.sellerLaw j)) {t : Profile B S}
    (ht : IsSupportProfile m t) (i : B) (z : ℝ) (M : Finset (B × S)) :
    (mech m q sB sS).alloc (updateBuyer t i z) M =
      if NN (sB i) z = 0 then (if M = ∅ then 1 else 0)
      else q (updateBuyer t i (en (sB i) (NN (sB i) z - 1))) M := by
  have hb : ∀ i, t.1 i ∈ sB i := fun i => by
    have := ht.1 i; rw [← HB i] at this; exact this
  have hs : ∀ j, t.2 j ∈ sS j := fun j => by
    have := ht.2 j; rw [← HS j] at this; exact this
  show Gq sB sS q (idx sB sS (updateBuyer t i z)) M = _
  by_cases hz : NN (sB i) z = 0
  · rw [if_pos hz, Gq_nok]
    rintro ⟨h1, -⟩
    exact h1 i (by simpa [idx, updateBuyer] using hz)
  · rw [if_neg hz, Gq_ok]
    · congr 1
      refine Prod.ext ?_ ?_
      · funext i'
        by_cases h : i' = i
        · subst h; simp [dec, idx, updateBuyer]
        · simp only [dec, idx, updateBuyer, Function.update_of_ne h]
          exact (idxB_supp (hb i')).2
      · funext j; simp only [dec, idx, updateBuyer]; exact (idxS_supp (hs j)).2
    · refine ⟨fun i' => ?_, fun j => ?_⟩
      · by_cases h : i' = i
        · subst h; simpa [idx, updateBuyer] using hz
        · simp only [idx, updateBuyer, Function.update_of_ne h]; exact (idxB_supp (hb i')).1
      · simp only [idx, updateBuyer]; exact (idxS_supp (hs j)).1

theorem mech_allocS (HB : ∀ i, (↑(sB i) : Set ℝ) = atoms (m.buyerLaw i))
    (HS : ∀ j, (↑(sS j) : Set ℝ) = atoms (m.sellerLaw j)) {t : Profile B S}
    (ht : IsSupportProfile m t) (j : S) (w : ℝ) (M : Finset (B × S)) :
    (mech m q sB sS).alloc (updateSeller t j w) M =
      if NN (TS sS j) (-w) = 0 then (if M = ∅ then 1 else 0)
      else q (updateSeller t j (-en (TS sS j) (NN (TS sS j) (-w) - 1))) M := by
  have hb : ∀ i, t.1 i ∈ sB i := fun i => by
    have := ht.1 i; rw [← HB i] at this; exact this
  have hs : ∀ j, t.2 j ∈ sS j := fun j => by
    have := ht.2 j; rw [← HS j] at this; exact this
  show Gq sB sS q (idx sB sS (updateSeller t j w)) M = _
  by_cases hz : NN (TS sS j) (-w) = 0
  · rw [if_pos hz, Gq_nok]
    rintro ⟨-, h2⟩
    exact h2 j (by simpa [idx, updateSeller] using hz)
  · rw [if_neg hz, Gq_ok]
    · congr 1
      refine Prod.ext ?_ ?_
      · funext i; simp only [dec, idx, updateSeller]; exact (idxB_supp (hb i)).2
      · funext j'
        by_cases h : j' = j
        · subst h; simp [dec, idx, updateSeller]
        · simp only [dec, idx, updateSeller, Function.update_of_ne h]
          exact (idxS_supp (hs j')).2
    · refine ⟨fun i => ?_, fun j' => ?_⟩
      · simp only [idx, updateSeller]; exact (idxB_supp (hb i)).1
      · by_cases h : j' = j
        · subst h; simpa [idx, updateSeller] using hz
        · simp only [idx, updateSeller, Function.update_of_ne h]; exact (idxS_supp (hs j')).1

theorem mech_interimB (hae : ∀ᵐ t ∂typeMeasure m, IsSupportProfile m t ∧ InUnitCube t)
    (HB : ∀ i, (↑(sB i) : Set ℝ) = atoms (m.buyerLaw i))
    (HS : ∀ j, (↑(sS j) : Set ℝ) = atoms (m.sellerLaw j)) (i : B) (z : ℝ) :
    interimBuyerService m (mech m q sB sS).alloc i z =
      if NN (sB i) z = 0 then 0 else xB m q sB i (NN (sB i) z - 1) := by
  by_cases hz : NN (sB i) z = 0
  · rw [if_pos hz]
    unfold interimBuyerService
    have : ∀ᵐ t ∂typeMeasure m,
        buyerService m (mech m q sB sS).alloc (updateBuyer t i z) i = 0 := by
      filter_upwards [hae] with t ht
      unfold buyerService edgeProb
      refine sum_eq_zero fun e he => sum_eq_zero fun M hM => ?_
      rw [mech_allocB m q sB sS HB HS ht.1, if_pos hz, if_neg]
      rintro rfl; simp at hM
    rw [integral_congr_ae this, integral_zero]
  · rw [if_neg hz]
    unfold xB interimBuyerService
    refine integral_congr_ae ?_
    filter_upwards [hae] with t ht
    unfold buyerService edgeProb
    simp only [mech_allocB m q sB sS HB HS ht.1, if_neg hz]

theorem mech_interimS (hae : ∀ᵐ t ∂typeMeasure m, IsSupportProfile m t ∧ InUnitCube t)
    (HB : ∀ i, (↑(sB i) : Set ℝ) = atoms (m.buyerLaw i))
    (HS : ∀ j, (↑(sS j) : Set ℝ) = atoms (m.sellerLaw j)) (j : S) (w : ℝ) :
    interimSellerService m (mech m q sB sS).alloc j w =
      if NN (TS sS j) (-w) = 0 then 0 else yS m q sS j (NN (TS sS j) (-w) - 1) := by
  by_cases hz : NN (TS sS j) (-w) = 0
  · rw [if_pos hz]
    unfold interimSellerService
    have : ∀ᵐ t ∂typeMeasure m,
        sellerService m (mech m q sB sS).alloc (updateSeller t j w) j = 0 := by
      filter_upwards [hae] with t ht
      unfold sellerService edgeProb
      refine sum_eq_zero fun e he => sum_eq_zero fun M hM => ?_
      rw [mech_allocS m q sB sS HB HS ht.1, if_pos hz, if_neg]
      rintro rfl; simp at hM
    rw [integral_congr_ae this, integral_zero]
  · rw [if_neg hz]
    unfold yS interimSellerService
    refine integral_congr_ae ?_
    filter_upwards [hae] with t ht
    unfold sellerService edgeProb
    simp only [mech_allocS m q sB sS HB HS ht.1, if_neg hz]

theorem mech_pay (hm : m.IsValid) (i : B) (z : ℝ) :
    interimPay m (mech m q sB sS) i z = PB m q sB i (NN (sB i) z) := by
  haveI := Meas.typeMeasure_isProb m hm
  simp [interimPay, mech, updateBuyer]

theorem mech_recv (hm : m.IsValid) (j : S) (w : ℝ) :
    interimRecv m (mech m q sB sS) j w = RS m q sS j (NN (TS sS j) (-w)) := by
  haveI := Meas.typeMeasure_isProb m hm
  simp [interimRecv, mech, updateSeller]

theorem utilB (i : B) (v : ℝ) (n : ℕ) :
    v * (if n = 0 then 0 else xB m q sB i (n - 1)) - PB m q sB i n =
      uu (sB i) (xB m q sB i) v n := by
  unfold PB uu wU; split_ifs <;> ring

theorem utilS (j : S) (c : ℝ) (n : ℕ) :
    RS m q sS j n - c * (if n = 0 then 0 else yS m q sS j (n - 1)) =
      uu (TS sS j) (yS m q sS j) (-c) n := by
  unfold RS uu wU; split_ifs <;> ring

end

theorem uu_bic (T : Finset ℝ) (x : ℕ → ℝ) (hxm : MonoL x T.card)
    (hx0 : ∀ k, k < T.card → 0 ≤ x k) (v z : ℝ) :
    uu T x v (NN T z) ≤ uu T x v (NN T v) ∧ 0 ≤ uu T x v (NN T v) := by
  have hIR : 0 ≤ uu T x v (NN T v) := by
    rcases NN_cases T v with ⟨h0, -⟩ | ⟨k, hk, hn, h1, -⟩
    · simp [uu, h0]
    · rw [uu, hn, if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
      exact wU_nonneg (en_mono T) hx0 hk h1
  refine ⟨?_, hIR⟩
  rcases NN_cases T z with ⟨hz0, -⟩ | ⟨j, hj, hzn, -, -⟩
  · rw [uu, if_pos hz0]; exact hIR
  · rw [uu, hzn, if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel]
    rcases NN_cases T v with ⟨hv0, hv1⟩ | ⟨k, hk, hvn, h1, h2⟩
    · rw [uu, if_pos hv0]
      exact wU_nonpos (en_mono T) hxm hx0 hj (hv1 (by omega)).le
    · rw [uu, hvn, if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
      rcases le_total j k with hjk | hkj
      · exact wU_le_up (en_mono T) hxm hjk hk h1
      · exact wU_le_down (en_mono T) hxm hkj hj (fun h => (h2 h).le)

end SecondBestMatch.L32Aux
namespace SecondBestMatch.L32Aux

variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]

section
variable (m : Market B S) (q : Profile B S → Finset (B × S) → ℝ) (sB : B → Finset ℝ)
  (sS : S → Finset ℝ)

theorem xB_mono (hq : InPolytope m q) (HB : ∀ i, (↑(sB i) : Set ℝ) = atoms (m.buyerLaw i))
    (i : B) : MonoL (xB m q sB i) (sB i).card := fun k k' hkk' hk' =>
  hq.buyer_mono i _ (by rw [← HB i]; exact en_mem _ (by omega)) _
    (by rw [← HB i]; exact en_mem _ hk') (en_le _ hkk' hk')

theorem yS_mono (hq : InPolytope m q) (HS : ∀ j, (↑(sS j) : Set ℝ) = atoms (m.sellerLaw j))
    (j : S) : MonoL (yS m q sS j) (TS sS j).card := fun k k' hkk' hk' =>
  hq.seller_anti j _ (by rw [← HS j]; exact mem_TS.1 (en_mem _ hk')) _
    (by rw [← HS j]; exact mem_TS.1 (en_mem _ (by omega))) (neg_le_neg (en_le _ hkk' hk'))

theorem xB_nonneg (hq : InPolytope m q)
    (hae : ∀ᵐ t ∂typeMeasure m, IsSupportProfile m t ∧ InUnitCube t)
    (HB : ∀ i, (↑(sB i) : Set ℝ) = atoms (m.buyerLaw i)) (i : B) :
    ∀ k, k < (sB i).card → 0 ≤ xB m q sB i k := by
  intro k hk
  unfold xB interimBuyerService
  refine integral_nonneg_of_ae ?_
  filter_upwards [hae] with t ht
  have hsp := supp_updB ht.1 (z := en (sB i) k) (by rw [← HB i]; exact en_mem _ hk)
  unfold buyerService edgeProb
  exact sum_nonneg fun e _ => sum_nonneg fun M _ => hq.nonneg _ hsp M

theorem yS_nonneg (hq : InPolytope m q)
    (hae : ∀ᵐ t ∂typeMeasure m, IsSupportProfile m t ∧ InUnitCube t)
    (HS : ∀ j, (↑(sS j) : Set ℝ) = atoms (m.sellerLaw j)) (j : S) :
    ∀ k, k < (TS sS j).card → 0 ≤ yS m q sS j k := by
  intro k hk
  unfold yS interimSellerService
  refine integral_nonneg_of_ae ?_
  filter_upwards [hae] with t ht
  have hsp := supp_updS ht.1 (z := -en (TS sS j) k) (by rw [← HS j]; exact mem_TS.1 (en_mem _ hk))
  unfold sellerService edgeProb
  exact sum_nonneg fun e _ => sum_nonneg fun M _ => hq.nonneg _ hsp M

theorem measurable_idx : Measurable (idx (B := B) (S := S) sB sS) := by
  unfold idx
  refine Measurable.prodMk (measurable_pi_iff.2 fun i => ?_) (measurable_pi_iff.2 fun j => ?_)
  · exact (measurable_NN _).comp ((measurable_pi_apply i).comp measurable_fst)
  · exact (measurable_NN _).comp (((measurable_pi_apply j).comp measurable_snd).neg)

theorem mech_adm (hm : IsUnitMarket m)
    (hint : ∀ f : Profile B S → ℝ, Integrable f (typeMeasure m)) (hq : InPolytope m q)
    (HB : ∀ i, (↑(sB i) : Set ℝ) = atoms (m.buyerLaw i))
    (HS : ∀ j, (↑(sS j) : Set ℝ) = atoms (m.sellerLaw j)) :
    IsAdmissible m (mech m q sB sS) := by
  have hfam : (∅ : Finset (B × S)) ∈ m.family := by
    obtain ⟨M0, hM0⟩ := hm.1.family_nonempty
    exact hm.1.family_downward M0 hM0 ∅ (Finset.empty_subset _)
  have hdec : ∀ t, Ok (idx sB sS t) → IsSupportProfile m (dec sB sS (idx sB sS t)) := by
    rintro t ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun j => ?_⟩
    · rw [← HB i]
      have h3 : NN (sB i) (t.1 i) ≤ (sB i).card := NN_le _ _
      have h4 : NN (sB i) (t.1 i) ≠ 0 := h1 i
      exact en_mem _ (show NN (sB i) (t.1 i) - 1 < (sB i).card by omega)
    · rw [← HS j]
      have h3 : NN (TS sS j) (-t.2 j) ≤ (TS sS j).card := NN_le _ _
      have h4 : NN (TS sS j) (-t.2 j) ≠ 0 := h2 j
      exact mem_TS.1 (en_mem _ (show NN (TS sS j) (-t.2 j) - 1 < (TS sS j).card by omega))
  refine ⟨fun M => ?_, fun t _ M => ?_, fun t _ M hM => ?_, fun t _ => ?_, fun i => hint _,
    fun i z _ => hint _, fun j => hint _, fun j z _ => hint _⟩
  · exact (measurable_of_countable (fun n => Gq sB sS q n M)).comp (measurable_idx sB sS)
  · show 0 ≤ Gq sB sS q (idx sB sS t) M
    by_cases h : Ok (idx sB sS t)
    · rw [Gq_ok h]; exact hq.nonneg _ (hdec t h) M
    · rw [Gq_nok h]; split_ifs <;> norm_num
  · show Gq sB sS q (idx sB sS t) M = 0
    by_cases h : Ok (idx sB sS t)
    · rw [Gq_ok h]; exact hq.feasible _ (hdec t h) M hM
    · rw [Gq_nok h, if_neg]; rintro rfl; exact hM hfam
  · show ∑ M ∈ m.family, Gq sB sS q (idx sB sS t) M = 1
    by_cases h : Ok (idx sB sS t)
    · simp only [Gq_ok h]; exact hq.sum_one _ (hdec t h)
    · simp only [Gq_nok h]; rw [Finset.sum_ite_eq' m.family ∅ (fun _ => (1 : ℝ)), if_pos hfam]

theorem mech_bic (hm : IsUnitMarket m) (hq : InPolytope m q)
    (hae : ∀ᵐ t ∂typeMeasure m, IsSupportProfile m t ∧ InUnitCube t)
    (HB : ∀ i, (↑(sB i) : Set ℝ) = atoms (m.buyerLaw i))
    (HS : ∀ j, (↑(sS j) : Set ℝ) = atoms (m.sellerLaw j)) :
    IsBIC m (mech m q sB sS) ∧ IsInterimIR m (mech m q sB sS) := by
  have hbB := fun i v z => uu_bic (sB i) (xB m q sB i) (xB_mono m q sB hq HB i)
    (xB_nonneg m q sB hq hae HB i) v z
  have hbS := fun j v z => uu_bic (TS sS j) (yS m q sS j) (yS_mono m q sS hq HS j)
    (yS_nonneg m q sS hq hae HS j) v z
  refine ⟨⟨fun i v _ z _ => ?_, fun j c _ w _ => ?_⟩, ⟨fun i v _ => ?_, fun j c _ => ?_⟩⟩
  · rw [mech_interimB m q sB sS hae HB HS, mech_interimB m q sB sS hae HB HS,
      mech_pay m q sB sS hm.1, mech_pay m q sB sS hm.1, utilB, utilB]
    exact (hbB i v z).1
  · rw [mech_interimS m q sB sS hae HB HS, mech_interimS m q sB sS hae HB HS,
      mech_recv m q sB sS hm.1, mech_recv m q sB sS hm.1, utilS, utilS]
    exact (hbS j (-c) (-w)).1
  · rw [mech_interimB m q sB sS hae HB HS, mech_pay m q sB sS hm.1, utilB]
    exact (hbB i v v).2
  · rw [mech_interimS m q sB sS hae HB HS, mech_recv m q sB sS hm.1, utilS]
    exact (hbS j (-c) (-c)).2

theorem mech_payInt (hm : IsUnitMarket m)
    (hint : ∀ f : Profile B S → ℝ, Integrable f (typeMeasure m))
    (HB : ∀ i, (↑(sB i) : Set ℝ) = atoms (m.buyerLaw i))
    (HB2 : ∀ i, m.buyerLaw i (↑(sB i) : Set ℝ)ᶜ = 0) (i : B) :
    ∫ t, (mech m q sB sS).pay t i ∂typeMeasure m =
      ∑ k ∈ range (sB i).card, (m.buyerLaw i).real {en (sB i) k} *
        discVirtualValue (m.buyerLaw i) (en (sB i) k) *
          interimBuyerService m q i (en (sB i) k) := by
  haveI : IsProbabilityMeasure (m.buyerLaw i) := (hm.1.buyerLaw_valid i).1
  haveI := Meas.typeMeasure_isProb m hm.1
  rw [decompB m hm.1 hint i (sB i) (HB2 i) (fun t => (mech m q sB sS).pay t i), sum_en]
  have h1 : ∀ k ∈ range (sB i).card,
      ∫ t, (mech m q sB sS).pay (updateBuyer t i (en (sB i) k)) i ∂typeMeasure m =
        en (sB i) k * xB m q sB i k - Ub (en (sB i)) (xB m q sB i) k := by
    intro k hk
    simp [mech, updateBuyer, NN_en _ (Finset.mem_range.1 hk), PB]
  rw [sum_congr rfl fun k hk => by rw [h1 k hk]]
  rw [rev_id (en (sB i)) (xB m q sB i) (fun k => (m.buyerLaw i).real {en (sB i) k})]
  refine sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  beta_reduce
  rw [← phiB _ (sB i) (HB i) (HB2 i) hk]
  rfl

theorem mech_recvInt (hm : IsUnitMarket m)
    (hint : ∀ f : Profile B S → ℝ, Integrable f (typeMeasure m))
    (HS : ∀ j, (↑(sS j) : Set ℝ) = atoms (m.sellerLaw j))
    (HS2 : ∀ j, m.sellerLaw j (↑(sS j) : Set ℝ)ᶜ = 0) (j : S) :
    ∫ t, (mech m q sB sS).recv t j ∂typeMeasure m =
      ∑ k ∈ range ((sS j).image Neg.neg).card,
        (m.sellerLaw j).real {-en ((sS j).image Neg.neg) k} *
          discVirtualCost (m.sellerLaw j) (-en ((sS j).image Neg.neg) k) *
            interimSellerService m q j (-en ((sS j).image Neg.neg) k) := by
  haveI : IsProbabilityMeasure (m.sellerLaw j) := (hm.1.sellerLaw_valid j).1
  haveI := Meas.typeMeasure_isProb m hm.1
  rw [decompS m hm.1 hint j (sS j) (HS2 j) (fun t => (mech m q sB sS).recv t j),
    sum_negimage]
  have h1 : ∀ k ∈ range ((sS j).image Neg.neg).card,
      ∫ t, (mech m q sB sS).recv (updateSeller t j (-en ((sS j).image Neg.neg) k)) j
        ∂typeMeasure m =
        -(en ((sS j).image Neg.neg) k * yS m q sS j k) +
          Ub (en ((sS j).image Neg.neg)) (yS m q sS j) k := by
    intro k hk
    have : NN ((sS j).image Neg.neg) (en ((sS j).image Neg.neg) k) = k + 1 :=
      NN_en _ (Finset.mem_range.1 hk)
    simp [mech, updateSeller, RS, TS, this]
  rw [sum_congr rfl fun k hk => by rw [h1 k hk]]
  have hrev := rev_id (en ((sS j).image Neg.neg)) (yS m q sS j)
    (fun k => (m.sellerLaw j).real {-en ((sS j).image Neg.neg) k}) ((sS j).image Neg.neg).card
  have e1 : ∑ k ∈ range ((sS j).image Neg.neg).card, (m.sellerLaw j).real
      {-en ((sS j).image Neg.neg) k} * (-(en ((sS j).image Neg.neg) k * yS m q sS j k) +
        Ub (en ((sS j).image Neg.neg)) (yS m q sS j) k) =
      -∑ k ∈ range ((sS j).image Neg.neg).card, (m.sellerLaw j).real
        {-en ((sS j).image Neg.neg) k} * (en ((sS j).image Neg.neg) k * yS m q sS j k -
          Ub (en ((sS j).image Neg.neg)) (yS m q sS j) k) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun k _ => by ring
  rw [e1, hrev, ← sum_neg_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have := psiS (m.sellerLaw j) (sS j) (HS j) (HS2 j) hk
  have hy : yS m q sS j k = interimSellerService m q j (-en ((sS j).image Neg.neg) k) := rfl
  rw [mul_assoc, ← hy, ← mul_assoc, this]
  ring

end

end SecondBestMatch.L32Aux
namespace SecondBestMatch.L32Aux

variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]

theorem clause1 (m : Market B S) (hm : IsUnitMarket m)
    (hae : ∀ᵐ t ∂typeMeasure m, IsSupportProfile m t ∧ InUnitCube t)
    (hint : ∀ f : Profile B S → ℝ, Integrable f (typeMeasure m))
    (q : Profile B S → Finset (B × S) → ℝ) (sB : B → Finset ℝ) (sS : S → Finset ℝ)
    (HB : ∀ i, (↑(sB i) : Set ℝ) = atoms (m.buyerLaw i))
    (HB2 : ∀ i, m.buyerLaw i (↑(sB i) : Set ℝ)ᶜ = 0)
    (HS : ∀ j, (↑(sS j) : Set ℝ) = atoms (m.sellerLaw j))
    (HS2 : ∀ j, m.sellerLaw j (↑(sS j) : Set ℝ)ᶜ = 0)
    (A : Mechanism B S) (hBIC : IsBIC m A) (hIR : IsInterimIR m A)
    (hagr : ∀ t, IsSupportProfile m t → ∀ M, A.alloc t M = q t M) :
    ∫ t, (∑ i, A.pay t i - ∑ j, A.recv t j) ∂typeMeasure m ≤ virtGFT m q := by
  rw [integral_sub (hint (fun t => ∑ i, A.pay t i)) (hint (fun t => ∑ j, A.recv t j)),
    integral_finsetSum _ (fun i _ => hint _), integral_finsetSum _ (fun j _ => hint _),
    virt_split m hint q]
  refine sub_le_sub (sum_le_sum fun i _ => ?_) (sum_le_sum fun j _ => ?_)
  · rw [int_phiB m hm.1 hint q i (sB i) (HB2 i)]
    exact payB_le m hm hae hint q A hBIC hIR hagr i (sB i) (HB i) (HB2 i)
  · rw [int_psiS m hm.1 hint q j (sS j) (HS2 j)]
    exact recvS_ge m hm hae hint q A hBIC hIR hagr j (sS j) (HS j) (HS2 j)

theorem clause2 (m : Market B S) (hm : IsUnitMarket m)
    (hint : ∀ f : Profile B S → ℝ, Integrable f (typeMeasure m))
    (q : Profile B S → Finset (B × S) → ℝ) (sB : B → Finset ℝ) (sS : S → Finset ℝ)
    (HB : ∀ i, (↑(sB i) : Set ℝ) = atoms (m.buyerLaw i))
    (HB2 : ∀ i, m.buyerLaw i (↑(sB i) : Set ℝ)ᶜ = 0)
    (HS : ∀ j, (↑(sS j) : Set ℝ) = atoms (m.sellerLaw j))
    (HS2 : ∀ j, m.sellerLaw j (↑(sS j) : Set ℝ)ᶜ = 0) :
    ∫ t, (∑ i, (mech m q sB sS).pay t i - ∑ j, (mech m q sB sS).recv t j) ∂typeMeasure m =
      virtGFT m q := by
  rw [integral_sub (hint (fun t => ∑ i, (mech m q sB sS).pay t i))
      (hint (fun t => ∑ j, (mech m q sB sS).recv t j)),
    integral_finsetSum _ (fun i _ => hint _), integral_finsetSum _ (fun j _ => hint _),
    virt_split m hint q]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [int_phiB m hm.1 hint q i (sB i) (HB2 i), mech_payInt m q sB sS hm hint HB HB2 i]
  · refine sum_congr rfl fun j _ => ?_
    rw [int_psiS m hm.1 hint q j (sS j) (HS2 j), mech_recvInt m q sB sS hm hint HS HS2 j]

theorem budget_split (m : Market B S)
    (hint : ∀ f : Profile B S → ℝ, Integrable f (typeMeasure m)) (A : Mechanism B S) :
    ∫ t, (∑ i, A.pay t i - ∑ j, A.recv t j) ∂typeMeasure m =
      ∑ i, ∫ t, A.pay t i ∂typeMeasure m - ∑ j, ∫ t, A.recv t j ∂typeMeasure m := by
  rw [integral_sub (hint (fun t => ∑ i, A.pay t i)) (hint (fun t => ∑ j, A.recv t j)),
    integral_finsetSum _ (fun i _ => hint _), integral_finsetSum _ (fun j _ => hint _)]

end SecondBestMatch.L32Aux

open MatchingGFT.TightE SecondBestMatch

theorem solution {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S] (m : Market B S) (hm : IsUnitMarket m) (hfs : IsFiniteSupportMarket m)
    (q : Profile B S → Finset (B × S) → ℝ) (hq : InPolytope m q) :
    (∀ A : Mechanism B S, IsAdmissible m A → IsBIC m A → IsInterimIR m A →
      (∀ t, IsSupportProfile m t → ∀ M, A.alloc t M = q t M) →
        ∫ t, (∑ i, A.pay t i - ∑ j, A.recv t j) ∂typeMeasure m ≤ virtGFT m q) ∧
    (∃ A : Mechanism B S, IsAdmissible m A ∧ IsBIC m A ∧ IsInterimIR m A ∧
      (∀ t, IsSupportProfile m t → ∀ M, A.alloc t M = q t M) ∧
        ∫ t, (∑ i, A.pay t i - ∑ j, A.recv t j) ∂typeMeasure m = virtGFT m q) ∧
    ((∃ A : Mechanism B S, IsAdmissible m A ∧ IsBIC m A ∧ IsInterimIR m A ∧ IsExAnteWBB m A ∧
        (∀ t, IsSupportProfile m t → ∀ M, A.alloc t M = q t M)) ↔ 0 ≤ virtGFT m q) := by
  obtain ⟨hae, hint⟩ := SecondBestMatch.finiteSupport_ae_integrable m hm hfs
  choose sB HB HB2 using fun i => SecondBestMatch.L32Aux.atoms_fin (m.buyerLaw i) (hfs.1 i)
  choose sS HS HS2 using fun j => SecondBestMatch.L32Aux.atoms_fin (m.sellerLaw j) (hfs.2 j)
  have c1 : ∀ A : Mechanism B S, IsAdmissible m A → IsBIC m A → IsInterimIR m A →
      (∀ t, IsSupportProfile m t → ∀ M, A.alloc t M = q t M) →
        ∫ t, (∑ i, A.pay t i - ∑ j, A.recv t j) ∂typeMeasure m ≤ virtGFT m q :=
    fun A _ hB hI hg => L32Aux.clause1 m hm hae hint q sB sS HB HB2 HS HS2 A hB hI hg
  have hbic := L32Aux.mech_bic m q sB sS hm hq hae HB HS
  have hadm := L32Aux.mech_adm m q sB sS hm hint hq HB HS
  have hagr : ∀ t, IsSupportProfile m t → ∀ M, (L32Aux.mech m q sB sS).alloc t M = q t M :=
    fun t ht M => L32Aux.mech_alloc_supp m q sB sS HB HS ht M
  have c2 := L32Aux.clause2 m hm hint q sB sS HB HB2 HS HS2
  refine ⟨c1, ⟨L32Aux.mech m q sB sS, hadm, hbic.1, hbic.2, hagr, c2⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨A, hA1, hA2, hA3, hA4, hA5⟩
    have h1 := c1 A hA1 hA2 hA3 hA5
    rw [L32Aux.budget_split m hint A] at h1
    unfold IsExAnteWBB at hA4
    linarith
  · intro h
    refine ⟨L32Aux.mech m q sB sS, hadm, hbic.1, hbic.2, ?_, hagr⟩
    rw [L32Aux.budget_split m hint] at c2
    unfold IsExAnteWBB
    linarith
