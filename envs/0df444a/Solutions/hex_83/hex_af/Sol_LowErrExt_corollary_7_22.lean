-- Prove2me | solution 1 for LowErrExt.corollary_7_22
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:34:45.581634+00:00
-- url     : https://prove2.me/submissions/892c1900-a8b8-4906-8708-2dfb5181ce82

import Mathlib
import Definitions.hex_1d.hex_1b.Def_LowErrExt_condOn
import Definitions.hex_18.hex_c9.Def_LowErrExt_IsCoset
import Definitions.hex_dd.hex_5f.Def_LowErrExt_IsBlockSpread
import Definitions.hex_43.hex_0d.Def_LowErrExt_H2

set_option autoImplicit false

namespace LE722
open LowErrExt

section prob
variable {α β : Type} [Fintype α]

lemma mass_le_one (X : PMF α) (S : Set α) : X.toOuterMeasure S ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, ← PMF.tsum_coe X]
  exact ENNReal.tsum_le_tsum (fun x => Set.indicator_le_self _ _ _)

lemma mass_ne_top (X : PMF α) (S : Set α) : X.toOuterMeasure S ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (mass_le_one X S)

lemma exists_of_mass (X : PMF α) (S : Set α) (h : X.toOuterMeasure S ≠ 0) :
    ∃ a ∈ S, a ∈ X.support := by
  rw [Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff] at h
  obtain ⟨a, ha1, ha2⟩ := h
  exact ⟨a, ha2, ha1⟩

lemma condOn_eq (X : PMF α) (S : Set α) (h : ∃ a ∈ S, a ∈ X.support) :
    condOn X S = X.filter S h := by
  unfold condOn; rw [dif_pos h]

lemma filter_map_apply (X : PMF α) (S : Set α) (h : ∃ a ∈ S, a ∈ X.support) (f : α → β) (c : β) :
    ((X.filter S h).map f) c
      = X.toOuterMeasure (S ∩ f ⁻¹' {c}) / X.toOuterMeasure S := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
    div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr (fun x => ?_)
  by_cases hx : x ∈ f ⁻¹' {c}
  · by_cases hs : x ∈ S
    · rw [Set.indicator_of_mem hx, PMF.filter_apply, Set.indicator_of_mem (Set.mem_inter hs hx),
        Set.indicator_of_mem hs]
    · rw [Set.indicator_of_mem hx, PMF.filter_apply, Set.indicator_of_notMem hs,
        Set.indicator_of_notMem (fun h' => hs h'.1), zero_mul]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h' => hx h'.2), zero_mul]

end prob

/-- If `H∞` of a distribution on a finite nonempty type is `< k`, some atom has mass `> 2^{-k}`. -/
lemma atom_of_minEntropy_lt {Q : Type} [Finite Q] [Nonempty Q] (Y : PMF Q) (k : ℝ)
    (h : FuzzyExtractors.Hamming.minEntropy Y < k) : ∃ c, (2 : ℝ) ^ (-k) < (Y c).toReal := by
  obtain ⟨c, hc⟩ := exists_eq_ciSup_of_finite (f := fun a => Y a)
  refine ⟨c, ?_⟩
  unfold FuzzyExtractors.Hamming.minEntropy at h
  rw [← hc] at h
  have hpos : 0 < (Y c).toReal := by
    obtain ⟨a, ha⟩ := Y.support_nonempty
    have hle : Y a ≤ Y c := by rw [hc]; exact le_ciSup (f := fun a => Y a) (OrderTop.bddAbove _) a
    have hYa : 0 < Y a := pos_iff_ne_zero.2 ((PMF.mem_support_iff _ _).1 ha)
    exact ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le hYa hle)) (PMF.apply_ne_top Y c)
  have : -k < Real.logb 2 (Y c).toReal := by linarith
  exact (Real.lt_logb_iff_rpow_lt (by norm_num) hpos).1 this


section main
variable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}

lemma proper_card (H K : AddSubgroup G) (h : ¬ H ≤ K) :
    2 * Nat.card ↥(H ⊓ K) ≤ Nat.card H := by
  have hle : H ⊓ K ≤ H := inf_le_left
  obtain ⟨m, hm⟩ := AddSubgroup.card_dvd_of_le hle
  have hpos : 0 < Nat.card ↥(H ⊓ K) := Nat.card_pos
  have hHpos : 0 < Nat.card H := Nat.card_pos
  have hm1 : m ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hm
    have : H ⊓ K = H := AddSubgroup.eq_of_le_of_card_ge hle hm.le
    exact h (this ▸ inf_le_right)
  have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hm; omega
  have : 2 ≤ m := by omega
  rw [hm]; nlinarith

lemma step (X : PMF (Fin n → G)) (k : ℝ) (hk : 0 ≤ k) :
    ∀ m : ℕ, ∀ H : AddSubgroup G, Nat.card H = m → ∀ b : Fin n → G,
      X.toOuterMeasure {x | ∀ i, x i - b i ∈ H} ≠ 0 →
      ∃ V' : Set (Fin n → G), IsCoset V' ∧
        probOf X {x | ∀ i, x i - b i ∈ H} * (2 : ℝ) ^ (-(Real.logb 2 m * k)) ≤ probOf X V' ∧
        IsBlockSpreadInf k (condOn X V') := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro H hcard b hmass
  set V : Set (Fin n → G) := {x | ∀ i, x i - b i ∈ H} with hVdef
  have hVc : IsCoset V :=
    ⟨b, AddSubgroup.pi Set.univ (fun _ => H), fun x => by simp [hVdef, AddSubgroup.mem_pi]⟩
  have hex := exists_of_mass X V hmass
  have hm1 : 1 ≤ m := by rw [← hcard]; exact Nat.card_pos
  have hprob0 : 0 ≤ probOf X V := ENNReal.toReal_nonneg
  have hL0 : 0 ≤ Real.logb 2 m := Real.logb_nonneg (by norm_num) (by exact_mod_cast hm1)
  by_cases hsp : IsBlockSpreadInf k (condOn X V)
  · refine ⟨V, hVc, ?_, hsp⟩
    have : (2 : ℝ) ^ (-(Real.logb 2 m * k)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
        have : 0 ≤ Real.logb 2 m * k := by positivity
        linarith)
    nlinarith
  · unfold IsBlockSpreadInf at hsp
    push Not at hsp
    obtain ⟨K, hnc, hent⟩ := hsp
    obtain ⟨c, hc⟩ := atom_of_minEntropy_lt _ k hent
    rw [condOn_eq X V hex] at hnc
    rw [condOn_eq X V hex, filter_map_apply] at hc
    set f : (Fin n → G) → (Fin n → G ⧸ K) := fun x i => (QuotientAddGroup.mk (x i) : G ⧸ K) with hf
    set V2 : Set (Fin n → G) := V ∩ f ⁻¹' {c} with hV2
    have hmV : X.toOuterMeasure V ≠ ⊤ := mass_ne_top X V
    have hreal : (X.toOuterMeasure V2 / X.toOuterMeasure V).toReal
        = probOf X V2 / probOf X V := by
      unfold probOf; rw [ENNReal.toReal_div]
    rw [hreal] at hc
    have hpV : 0 < probOf X V := ENNReal.toReal_pos hmass hmV
    have h2k : (0 : ℝ) < 2 ^ (-k) := Real.rpow_pos_of_pos (by norm_num) _
    have hp2 : probOf X V * 2 ^ (-k) < probOf X V2 := by
      rw [lt_div_iff₀ hpV] at hc; linarith
    have hmass2 : X.toOuterMeasure V2 ≠ 0 := by
      intro h0
      have : probOf X V2 = 0 := by unfold probOf; rw [h0]; rfl
      rw [this] at hp2
      nlinarith
    obtain ⟨b', hb'2, _⟩ := exists_of_mass X V2 hmass2
    have hb'V : ∀ i, b' i - b i ∈ H := hb'2.1
    have hb'c : f b' = c := hb'2.2
    -- V2 as a product coset of H ⊓ K
    have hV2eq : V2 = {x | ∀ i, x i - b' i ∈ H ⊓ K} := by
      ext x
      simp only [hV2, hVdef, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage,
        Set.mem_singleton_iff, AddSubgroup.mem_inf]
      constructor
      · rintro ⟨hx, hq⟩ i
        refine ⟨?_, ?_⟩
        · have e : x i - b' i = (x i - b i) - (b' i - b i) := by abel
          rw [e]; exact H.sub_mem (hx i) (hb'V i)
        · have h1 : (QuotientAddGroup.mk (x i) : G ⧸ K) = QuotientAddGroup.mk (b' i) := by
            have := congrFun (hq.trans hb'c.symm) i; exact this
          have h2 := QuotientAddGroup.eq.1 h1
          have e : x i - b' i = -(-x i + b' i) := by abel
          rw [e]; exact K.neg_mem h2
      · intro hx
        refine ⟨fun i => ?_, ?_⟩
        · have e : x i - b i = (x i - b' i) + (b' i - b i) := by abel
          rw [e]; exact H.add_mem (hx i).1 (hb'V i)
        · rw [← hb'c]; funext i
          show (QuotientAddGroup.mk (x i) : G ⧸ K) = QuotientAddGroup.mk (b' i)
          rw [QuotientAddGroup.eq]
          have e : -x i + b' i = -(x i - b' i) := by abel
          rw [e]; exact K.neg_mem (hx i).2
    -- H is not contained in K, else the projection is constant
    have hHK : ¬ H ≤ K := by
      intro hle
      obtain ⟨y, hy, hne⟩ := hnc (f b)
      apply hne
      rw [PMF.support_map, PMF.support_filter] at hy
      obtain ⟨x, ⟨hxV, _⟩, rfl⟩ := hy
      funext i
      show (QuotientAddGroup.mk (x i) : G ⧸ K) = QuotientAddGroup.mk (b i)
      rw [QuotientAddGroup.eq]
      have e : -x i + b i = -(x i - b i) := by abel
      rw [e]; exact K.neg_mem (hle (hxV i))
    have hcard2 := proper_card H K hHK
    rw [hcard] at hcard2
    set h2 := Nat.card ↥(H ⊓ K) with hh2
    have hh2pos : 0 < h2 := Nat.card_pos
    have hlt : h2 < m := by omega
    have hlog : Real.logb 2 h2 ≤ Real.logb 2 m - 1 := by
      have h1 : Real.logb 2 ((2 : ℝ) * h2) ≤ Real.logb 2 m :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hcard2)
      rw [Real.logb_mul (by norm_num) (by exact_mod_cast hh2pos.ne'),
        Real.logb_self_eq_one (by norm_num)] at h1
      linarith
    rw [hV2eq] at hmass2 hp2
    obtain ⟨V', hV'c, hV'p, hV's⟩ := ih h2 hlt (H ⊓ K) rfl b' hmass2
    refine ⟨V', hV'c, le_trans ?_ hV'p, hV's⟩
    have hexp : -(Real.logb 2 m * k) ≤ -k + -(Real.logb 2 h2 * k) := by nlinarith
    have hpow : (2 : ℝ) ^ (-(Real.logb 2 m * k))
        ≤ 2 ^ (-k) * 2 ^ (-(Real.logb 2 h2 * k)) := by
      rw [← Real.rpow_add (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hq0 : (0 : ℝ) < 2 ^ (-(Real.logb 2 h2 * k)) := Real.rpow_pos_of_pos (by norm_num) _
    calc probOf X V * 2 ^ (-(Real.logb 2 m * k))
        ≤ probOf X V * (2 ^ (-k) * 2 ^ (-(Real.logb 2 h2 * k))) :=
          mul_le_mul_of_nonneg_left hpow hprob0
      _ = (probOf X V * 2 ^ (-k)) * 2 ^ (-(Real.logb 2 h2 * k)) := by ring
      _ ≤ probOf X {x | ∀ i, x i - b' i ∈ H ⊓ K} * 2 ^ (-(Real.logb 2 h2 * k)) :=
          mul_le_mul_of_nonneg_right hp2.le hq0.le

end main
end LE722

open LowErrExt LE722 in
theorem solution {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (hn : 0 < n)
    (X : PMF (Fin n → G)) (k : ℝ) (hk : 0 ≤ k) :
    ∃ V : Set (Fin n → G), IsCoset V ∧
      (2 : ℝ) ^ (-(H0 (Set.univ : Set G) * k)) ≤ probOf X V ∧
      IsBlockSpreadInf k (condOn X V) := by
  have hU : {x : Fin n → G | ∀ i, x i - (0 : Fin n → G) i ∈ (⊤ : AddSubgroup G)} = Set.univ := by
    ext x; simp
  have huniv : X.toOuterMeasure Set.univ = 1 :=
    (PMF.toOuterMeasure_apply_eq_one_iff X _).2 (Set.subset_univ _)
  obtain ⟨V, hVc, hp, hs⟩ := step X k hk _ (⊤ : AddSubgroup G) rfl 0
    (by rw [hU, huniv]; exact one_ne_zero)
  refine ⟨V, hVc, ?_, hs⟩
  have h1 : probOf X Set.univ = 1 := by unfold probOf; rw [huniv]; rfl
  rw [hU, h1, one_mul] at hp
  have hc : Nat.card (⊤ : AddSubgroup G) = Nat.card (Set.univ : Set G) :=
    Nat.card_congr ((AddSubgroup.topEquiv (G := G)).toEquiv.trans (Equiv.Set.univ G).symm)
  unfold H0
  rw [← hc]
  exact hp
