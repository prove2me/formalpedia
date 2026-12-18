-- Prove2me | solution 1 for ThermalMPSChain.theorem_7_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:24:54.947895+00:00
-- url     : https://prove2.me/submissions/095f24eb-4cb0-4a85-af32-b7d174784e69

import Mathlib
import Definitions.hex_3a.hex_a7.Def_ThermalMPSChain_GrowthSets
import Theorems.hex_d1.hex_3e.Thm_ThermalMPSChain_lemma_7_2
set_option autoImplicit false

open scoped BigOperators Matrix Nat

open ThermalMPSChain
open Classical

namespace L73Aux

variable {n : ℕ}

lemma Icc_union (l j K : ℕ) (hj1 : 1 ≤ j) (hjl : j ≤ l) :
    Finset.Icc 1 l ∪ Finset.Icc j (j + K - 1) = Finset.Icc 1 (max l (j + K - 1)) := by
  ext m
  simp only [Finset.mem_union, Finset.mem_Icc]
  omega

lemma union_snoc (K s N' : ℕ) (e : Fin s → Fin N') (x : Fin N') :
    growthUnion K (fun r : Fin (s + 1) => ((Fin.snoc e x : Fin (s + 1) → Fin N') r).val + 1) =
      growthUnion K (fun r => (e r).val + 1) ∪ edgeSites K (x.val + 1) := by
  ext m
  simp only [growthUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  rw [Fin.exists_fin_succ']
  simp [Fin.snoc_castSucc, Fin.snoc_last]


lemma valid_init (K s N' : ℕ) (hs : 1 ≤ s) (e : Fin s → Fin N') (x : Fin N')
    (h : IsValidGrowth K (fun r : Fin (s + 1) => ((Fin.snoc e x : Fin (s + 1) → Fin N') r).val + 1)) :
    IsValidGrowth K (fun r => (e r).val + 1) ∧
      (edgeSites K (x.val + 1) ∩ growthUnion K (fun r => (e r).val + 1)).Nonempty := by
  obtain ⟨_, h0, hstep⟩ := h
  refine ⟨⟨hs, ?_, ?_⟩, ?_⟩
  · intro r hr
    have := h0 (Fin.castSucc r) (by simpa using hr)
    simpa [Fin.snoc_castSucc] using this
  · intro r hr
    have := hstep (Fin.castSucc r) (by simpa using hr)
    simp only [Fin.snoc_castSucc] at this
    obtain ⟨m, hm⟩ := this
    refine ⟨m, ?_⟩
    rw [Finset.mem_inter] at hm ⊢
    refine ⟨hm.1, ?_⟩
    rw [Finset.mem_biUnion] at hm ⊢
    obtain ⟨q1, hq1, hm2⟩ := hm.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq1
    have hq2 : q1.val < s := by
      have := Fin.lt_def.mp hq1
      simp at this
      omega
    refine ⟨⟨q1.val, hq2⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Fin.lt_def] at hq1 ⊢
      simpa using hq1
    · have hc : q1 = Fin.castSucc ⟨q1.val, hq2⟩ := Fin.ext rfl
      rw [hc, Fin.snoc_castSucc] at hm2
      exact hm2
  · have := hstep (Fin.last s) (by simp; omega)
    simp only [Fin.snoc_last] at this
    obtain ⟨m, hm⟩ := this
    refine ⟨m, ?_⟩
    rw [Finset.mem_inter] at hm ⊢
    refine ⟨hm.1, ?_⟩
    rw [Finset.mem_biUnion] at hm
    obtain ⟨q1, hq1, hm2⟩ := hm.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq1
    have hq2 : q1.val < s := by
      have := Fin.lt_def.mp hq1
      simpa using this
    simp only [growthUnion, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨⟨q1.val, hq2⟩, ?_⟩
    have hc : q1 = Fin.castSucc ⟨q1.val, hq2⟩ := Fin.ext rfl
    rw [hc, Fin.snoc_castSucc] at hm2
    exact hm2


section g2
variable {K : ℕ}
lemma valid_interval (hK : 2 ≤ K) : ∀ (t : ℕ) (e : Fin t → Fin (n + 1 - K)),
    IsValidGrowth K (fun r => (e r).val + 1) →
      ∃ m, growthUnion K (fun r => (e r).val + 1) = Finset.Icc 1 m ∧ m ≤ n ∧ 1 ≤ m := by
  intro t
  induction t with
  | zero => intro e h; exact absurd h.1 (lt_irrefl 0)
  | succ t ih =>
    intro e h
    by_cases ht : t = 0
    · subst ht
      have h0 := h.2.1 0 rfl
      simp only [edgeSites, Finset.mem_Icc] at h0
      have he0 : (e 0).val = 0 := by omega
      have hN : 0 < n + 1 - K := (e 0).pos
      refine ⟨K, ?_, by omega, by omega⟩
      ext v
      simp only [growthUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, edgeSites,
        Finset.mem_Icc]
      constructor
      · rintro ⟨r, hr⟩
        have : r = 0 := Fin.ext (by have := r.isLt; simp)
        subst this
        omega
      · intro hv
        exact ⟨0, by omega⟩
    · rw [← Fin.snoc_init_self e] at h ⊢
      obtain ⟨hv, hmeet⟩ := valid_init K t (n + 1 - K) (by omega) (Fin.init e) (e (Fin.last t)) h
      obtain ⟨m, hm, hmn, hm1⟩ := ih (Fin.init e) hv
      rw [hm] at hmeet
      obtain ⟨v, hv1⟩ := hmeet
      rw [Finset.mem_inter] at hv1
      simp only [edgeSites, Finset.mem_Icc] at hv1
      have hx := (e (Fin.last t)).isLt
      refine ⟨max m ((e (Fin.last t)).val + 1 + K - 1), ?_, ?_, ?_⟩
      · rw [union_snoc, hm, edgeSites, Icc_union _ _ _ (by omega) (by omega)]
      · omega
      · omega

lemma valid_one (K : ℕ) (hK : 2 ≤ K) (x : Fin (n + 1 - K)) :
    IsValidGrowth K (fun _ : Fin 1 => x.val + 1) ↔ x.val = 0 := by
  constructor
  · intro h
    have := h.2.1 0 rfl
    simp only [edgeSites, Finset.mem_Icc] at this
    omega
  · intro hx
    refine ⟨Nat.one_pos, ?_, ?_⟩
    · intro s _
      simp only [edgeSites, Finset.mem_Icc]
      omega
    · intro s hs
      exfalso
      have := s.isLt
      omega

end g2

lemma Icc_eq (a b : ℕ) (ha : 1 ≤ a) (h : Finset.Icc 1 a = Finset.Icc 1 b) : a = b := by
  have h1 : a ∈ Finset.Icc 1 b := by rw [← h]; simp; omega
  simp at h1
  have h2 : b ∈ Finset.Icc 1 a := by rw [h]; simp; omega
  simp at h2
  omega

lemma count_step (n' t ℓ : ℕ) (ht : 1 ≤ t) :
    growthCount 2 n' (t + 1) ℓ ≤ (ℓ - 1) * growthCount 2 n' t ℓ + growthCount 2 n' t (ℓ - 1) := by
  set A := (Finset.univ : Finset (Fin (n' + 1 - 2))).filter (fun x => x.val + 2 ≤ ℓ) with hA
  set Bx := (Finset.univ : Finset (Fin (n' + 1 - 2))).filter (fun x => x.val + 2 = ℓ) with hBx
  have hsub : (growthSeqs 2 n' (t + 1) ℓ).image
      (fun e' => (Fin.init e', e' (Fin.last t))) ⊆
      (growthSeqs 2 n' t ℓ ×ˢ A) ∪ (growthSeqs 2 n' t (ℓ - 1) ×ˢ Bx) := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨e', he', rfl⟩ := hp
    simp only [growthSeqs, Finset.mem_filter, Finset.mem_univ, true_and] at he'
    obtain ⟨hv, hU⟩ := he'
    rw [← Fin.snoc_init_self e'] at hv hU
    obtain ⟨hvi, hmeet⟩ := valid_init 2 t (n' + 1 - 2) ht (Fin.init e') (e' (Fin.last t)) hv
    obtain ⟨c, hc, hcn, hc1⟩ := valid_interval (le_refl 2) t (Fin.init e') hvi
    rw [hc] at hmeet
    obtain ⟨v, hv'⟩ := hmeet
    simp only [Finset.mem_inter, edgeSites, Finset.mem_Icc] at hv'
    rw [union_snoc, hc, edgeSites, Icc_union _ _ _ (by omega) (by omega)] at hU
    have hl := Icc_eq _ _ (by omega) hU
    rw [Finset.mem_union]
    by_cases hx : (e' (Fin.last t)).val + 2 ≤ c
    · left
      rw [Finset.mem_product]
      refine ⟨?_, ?_⟩
      · simp only [growthSeqs, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hvi, ?_⟩
        rw [hc]; congr 1; omega
      · rw [hA, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
    · right
      rw [Finset.mem_product]
      refine ⟨?_, ?_⟩
      · simp only [growthSeqs, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hvi, ?_⟩
        rw [hc]; congr 1; omega
      · rw [hBx, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
  have hinj : Set.InjOn (fun e' : Fin (t + 1) → Fin (n' + 1 - 2) => (Fin.init e', e' (Fin.last t)))
      (growthSeqs 2 n' (t + 1) ℓ) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rw [← Fin.snoc_init_self a, ← Fin.snoc_init_self b, hab.1, hab.2]
  have hAc : A.card ≤ ℓ - 1 := by
    calc A.card ≤ (Finset.range (ℓ - 1)).card := by
          apply Finset.card_le_card_of_injOn (fun x => x.val)
          · intro x hx
            rw [hA, Finset.coe_filter] at hx
            simp only [Set.mem_setOf_eq] at hx
            simp only [Finset.coe_range, Set.mem_Iio]
            omega
          · intro x _ y _ hxy
            exact Fin.ext hxy
      _ = ℓ - 1 := Finset.card_range _
  have hBc : Bx.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    rw [hBx, Finset.mem_filter] at ha hb
    exact Fin.ext (by omega)
  unfold growthCount
  calc (growthSeqs 2 n' (t + 1) ℓ).card
      = ((growthSeqs 2 n' (t + 1) ℓ).image (fun e' => (Fin.init e', e' (Fin.last t)))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((growthSeqs 2 n' t ℓ ×ˢ A) ∪ (growthSeqs 2 n' t (ℓ - 1) ×ˢ Bx)).card :=
        Finset.card_le_card hsub
    _ ≤ (growthSeqs 2 n' t ℓ ×ˢ A).card + (growthSeqs 2 n' t (ℓ - 1) ×ˢ Bx).card :=
        Finset.card_union_le _ _
    _ = (growthSeqs 2 n' t ℓ).card * A.card + (growthSeqs 2 n' t (ℓ - 1)).card * Bx.card := by
        rw [Finset.card_product, Finset.card_product]
    _ ≤ (growthSeqs 2 n' t ℓ).card * (ℓ - 1) + (growthSeqs 2 n' t (ℓ - 1)).card * 1 := by
        gcongr
    _ = (ℓ - 1) * (growthSeqs 2 n' t ℓ).card + (growthSeqs 2 n' t (ℓ - 1)).card := by ring

lemma count_one (n' ℓ : ℕ) : growthCount 2 n' 1 ℓ ≤ if ℓ = 2 then 1 else 0 := by
  unfold growthCount
  have hsub : growthSeqs 2 n' 1 ℓ ⊆ Finset.univ.filter
      (fun e : Fin 1 → Fin (n' + 1 - 2) => (e 0).val = 0 ∧ ℓ = 2) := by
    intro e he
    simp only [growthSeqs, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    have h0 := he.1.2.1 0 rfl
    simp only [edgeSites, Finset.mem_Icc] at h0
    have he0 : (e 0).val = 0 := by omega
    refine ⟨he0, ?_⟩
    have hU := he.2
    have : growthUnion 2 (fun s => (e s).val + 1) = Finset.Icc 1 2 := by
      ext v
      simp only [growthUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, edgeSites,
        Finset.mem_Icc]
      constructor
      · rintro ⟨r, hr⟩
        have : r = 0 := Fin.ext (by have := r.isLt; simp)
        subst this
        omega
      · intro hv
        exact ⟨0, by omega⟩
    rw [this] at hU
    exact (Icc_eq 2 ℓ (by omega) hU).symm
  have hcard : (Finset.univ.filter
      (fun e : Fin 1 → Fin (n' + 1 - 2) => (e 0).val = 0 ∧ ℓ = 2)).card ≤ if ℓ = 2 then 1 else 0 := by
    split_ifs with hl
    · apply Finset.card_le_one.mpr
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      funext s
      have : s = 0 := Fin.ext (by have := s.isLt; simp)
      subst this
      exact Fin.ext (by omega)
    · simp [hl]
  exact le_trans (Finset.card_le_card hsub) hcard

lemma count_zero (n' t : ℕ) : growthCount 2 n' t 0 = 0 := by
  unfold growthCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  simp only [growthSeqs, Finset.mem_filter, Finset.mem_univ, true_and] at he
  obtain ⟨⟨ht, h0, _⟩, hU⟩ := he
  have h1 := h0 ⟨0, ht⟩ rfl
  have : 1 ∈ growthUnion 2 (fun s => (e s).val + 1) := by
    simp only [growthUnion, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨⟨0, ht⟩, h1⟩
  rw [hU] at this
  simp at this

lemma count_big (n' t ℓ : ℕ) (h : n' < ℓ) : growthCount 2 n' t ℓ = 0 := by
  unfold growthCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  simp only [growthSeqs, Finset.mem_filter, Finset.mem_univ, true_and] at he
  have : ℓ ∈ growthUnion 2 (fun s => (e s).val + 1) := by
    rw [he.2]; simp; omega
  simp only [growthUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, edgeSites,
    Finset.mem_Icc] at this
  obtain ⟨s, hs⟩ := this
  have := (e s).isLt
  omega

end L73Aux

namespace L73Aux

lemma desc_bound (n' : ℕ) : ∀ t, 1 ≤ t → ∀ j : ℕ,
    ∑ ℓ ∈ Finset.range (n' + 2), growthCount 2 n' t ℓ * j.descFactorial (ℓ - 1) ≤ j ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro j
    calc ∑ ℓ ∈ Finset.range (n' + 2), growthCount 2 n' 1 ℓ * j.descFactorial (ℓ - 1)
        ≤ ∑ ℓ ∈ Finset.range (n' + 2), (if ℓ = 2 then j else 0) := by
          apply Finset.sum_le_sum
          intro ℓ _
          have := count_one n' ℓ
          split_ifs at this ⊢ with hl
          · subst hl
            rw [show (2 : ℕ) - 1 = 1 by norm_num, Nat.descFactorial_one]
            calc growthCount 2 n' 1 2 * j ≤ 1 * j := Nat.mul_le_mul_right _ this
              _ = j := one_mul j
          · have : growthCount 2 n' 1 ℓ = 0 := by omega
            simp [this]
      _ ≤ j := by
          rw [Finset.sum_ite_eq']
          split_ifs <;> omega
      _ = j ^ 1 := (pow_one j).symm
  | succ t ht ih =>
    intro j
    have hshift : ∑ ℓ ∈ Finset.range (n' + 2), growthCount 2 n' t (ℓ - 1) * j.descFactorial (ℓ - 1) =
        ∑ ℓ ∈ Finset.range (n' + 2), growthCount 2 n' t ℓ * j.descFactorial ℓ := by
      rw [Finset.sum_range_succ' _ (n' + 1), Finset.sum_range_succ _ (n' + 1)]
      simp only [Nat.add_sub_cancel, Nat.zero_sub, count_zero, zero_mul, add_zero,
        count_big n' t (n' + 1) (by omega)]
    calc ∑ ℓ ∈ Finset.range (n' + 2), growthCount 2 n' (t + 1) ℓ * j.descFactorial (ℓ - 1)
        ≤ ∑ ℓ ∈ Finset.range (n' + 2), ((ℓ - 1) * growthCount 2 n' t ℓ +
            growthCount 2 n' t (ℓ - 1)) * j.descFactorial (ℓ - 1) :=
          Finset.sum_le_sum (fun ℓ _ => Nat.mul_le_mul_right _ (count_step n' t ℓ ht))
      _ = ∑ ℓ ∈ Finset.range (n' + 2), (ℓ - 1) * growthCount 2 n' t ℓ * j.descFactorial (ℓ - 1) +
          ∑ ℓ ∈ Finset.range (n' + 2), growthCount 2 n' t (ℓ - 1) * j.descFactorial (ℓ - 1) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro ℓ _
          ring
      _ = ∑ ℓ ∈ Finset.range (n' + 2), growthCount 2 n' t ℓ *
            ((ℓ - 1) * j.descFactorial (ℓ - 1) + j.descFactorial ℓ) := by
          rw [hshift, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro ℓ _
          ring
      _ ≤ ∑ ℓ ∈ Finset.range (n' + 2), growthCount 2 n' t ℓ * (j * j.descFactorial (ℓ - 1)) := by
          apply Finset.sum_le_sum
          intro ℓ _
          rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
          · subst h0; simp [count_zero]
          · apply Nat.mul_le_mul_left
            obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
            simp only [Nat.add_sub_cancel]
            rw [Nat.descFactorial_succ]
            by_cases hk : k ≤ j
            · have : k + (j - k) = j := by omega
              calc k * j.descFactorial k + (j - k) * j.descFactorial k
                  = (k + (j - k)) * j.descFactorial k := by ring
                _ = j * j.descFactorial k := by rw [this]
                _ ≤ j * j.descFactorial k := le_refl _
            · have : j.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
              simp [this]
      _ = j * ∑ ℓ ∈ Finset.range (n' + 2), growthCount 2 n' t ℓ * j.descFactorial (ℓ - 1) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ℓ _
          ring
      _ ≤ j * j ^ t := Nat.mul_le_mul_left _ (ih j)
      _ = j ^ (t + 1) := by ring

lemma hasSum_desc (k : ℕ) (x : ℝ) :
    HasSum (fun j : ℕ => ((j.descFactorial k : ℕ) : ℝ) * x ^ j / (j ! : ℝ)) (x ^ k * Real.exp x) := by
  rw [← hasSum_nat_add_iff' k]
  have h0 : ∑ i ∈ Finset.range k, ((i.descFactorial k : ℕ) : ℝ) * x ^ i / (i ! : ℝ) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi]
    simp
  rw [h0, sub_zero]
  have hexp : HasSum (fun i : ℕ => x ^ i / (i ! : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have := hexp.mul_left (x ^ k)
  have hfun : (fun i : ℕ => (((i + k).descFactorial k : ℕ) : ℝ) * x ^ (i + k) / ((i + k) ! : ℝ)) =
      (fun i : ℕ => x ^ k * (x ^ i / (i ! : ℝ))) := by
    funext i
    have hf := Nat.factorial_mul_descFactorial (show k ≤ i + k by omega)
    rw [show i + k - k = i by omega] at hf
    have hi : (i ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    have hik : ((i + k)! : ℝ) = (i ! : ℝ) * ((i + k).descFactorial k : ℕ) := by
      rw [← hf]; push_cast; ring
    rw [hik, pow_add]
    have hd : (((i + k).descFactorial k : ℕ) : ℝ) ≠ 0 := by
      have : 0 < (i + k).descFactorial k := Nat.descFactorial_pos.mpr (by omega)
      exact_mod_cast this.ne'
    field_simp
  rw [hfun]
  exact this

lemma series_bound (n' t : ℕ) (ht : 1 ≤ t) (x z : ℝ) (hx : 0 ≤ x) (hz : 0 < z) :
    ∑ ℓ ∈ Finset.range (n' + 2), x ^ ℓ * (growthCount 2 n' t ℓ : ℝ) ≤
      (t ! : ℝ) * Real.exp (x * Real.exp z) / z ^ t := by
  set S := ∑ ℓ ∈ Finset.range (n' + 2), (growthCount 2 n' t ℓ : ℝ) * x ^ (ℓ - 1) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ => by positivity)
  have hxS : ∑ ℓ ∈ Finset.range (n' + 2), x ^ ℓ * (growthCount 2 n' t ℓ : ℝ) = x * S := by
    rw [hS, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ℓ _
    rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
    · subst h0; simp [count_zero]
    · obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
  -- the exponential generating bound
  have hL : HasSum (fun j : ℕ => ∑ ℓ ∈ Finset.range (n' + 2), (growthCount 2 n' t ℓ : ℝ) *
      (((j.descFactorial (ℓ - 1) : ℕ) : ℝ) * x ^ j / (j ! : ℝ))) (Real.exp x * S) := by
    have := hasSum_sum (s := Finset.range (n' + 2)) (fun ℓ _ =>
      (hasSum_desc (ℓ - 1) x).mul_left (growthCount 2 n' t ℓ : ℝ))
    have hv : Real.exp x * S = ∑ ℓ ∈ Finset.range (n' + 2),
        (growthCount 2 n' t ℓ : ℝ) * (x ^ (ℓ - 1) * Real.exp x) := by
      rw [hS, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ℓ _
      ring
    rw [hv]
    exact this
  have hR : HasSum (fun j : ℕ => (t ! : ℝ) / z ^ t * ((x * Real.exp z) ^ j / (j ! : ℝ)))
      ((t ! : ℝ) / z ^ t * Real.exp (x * Real.exp z)) := by
    have hexp : HasSum (fun i : ℕ => (x * Real.exp z) ^ i / (i ! : ℝ)) (Real.exp (x * Real.exp z)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    exact hexp.mul_left _
  have hle : Real.exp x * S ≤ (t ! : ℝ) / z ^ t * Real.exp (x * Real.exp z) := by
    refine hasSum_le (fun j => ?_) hL hR
    have hj := desc_bound n' t ht j
    have hj' : ∑ ℓ ∈ Finset.range (n' + 2), (growthCount 2 n' t ℓ : ℝ) *
        ((j.descFactorial (ℓ - 1) : ℕ) : ℝ) ≤ (j : ℝ) ^ t := by exact_mod_cast hj
    have hpow : (j : ℝ) ^ t ≤ (t ! : ℝ) * Real.exp (z * j) / z ^ t := by
      have := Real.pow_div_factorial_le_exp (z * j) (by positivity) t
      rw [div_le_iff₀ (by positivity)] at this
      rw [le_div_iff₀ (by positivity)]
      rw [mul_pow] at this
      linarith
    have hfac : (0 : ℝ) < (j ! : ℝ) := by exact_mod_cast Nat.factorial_pos j
    calc ∑ ℓ ∈ Finset.range (n' + 2), (growthCount 2 n' t ℓ : ℝ) *
          (((j.descFactorial (ℓ - 1) : ℕ) : ℝ) * x ^ j / (j ! : ℝ))
        = (∑ ℓ ∈ Finset.range (n' + 2), (growthCount 2 n' t ℓ : ℝ) *
            ((j.descFactorial (ℓ - 1) : ℕ) : ℝ)) * (x ^ j / (j ! : ℝ)) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro ℓ _
          ring
      _ ≤ (j : ℝ) ^ t * (x ^ j / (j ! : ℝ)) := by gcongr
      _ ≤ (t ! : ℝ) * Real.exp (z * j) / z ^ t * (x ^ j / (j ! : ℝ)) := by gcongr
      _ = (t ! : ℝ) / z ^ t * ((x * Real.exp z) ^ j / (j ! : ℝ)) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          ring_nf
  have hxe : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [hxS]
  calc x * S ≤ Real.exp x * S := by gcongr
    _ ≤ (t ! : ℝ) / z ^ t * Real.exp (x * Real.exp z) := hle
    _ = (t ! : ℝ) * Real.exp (x * Real.exp z) / z ^ t := by ring

end L73Aux

namespace L73Aux

/-- `ψ = log φ` with `φ(u) = e^{1/log u} log(u+1/2) / (log u − log log u)` -/
noncomputable def psi (u : ℝ) : ℝ :=
  (Real.log u)⁻¹ + Real.log (Real.log (u + 1 / 2)) - Real.log (Real.log u - Real.log (Real.log u))

noncomputable def psi' (u : ℝ) : ℝ :=
  -(1 / u) / Real.log u ^ 2 + (1 / (u + 1 / 2)) / Real.log (u + 1 / 2) -
    (1 / u - (1 / u) / Real.log u) / (Real.log u - Real.log (Real.log u))

lemma L_pos (u : ℝ) (hu : 1 < u) : 0 < Real.log u := Real.log_pos hu

lemma D_pos (L : ℝ) (hL : 0 < L) : 0 < L - Real.log L := by
  have := Real.log_le_sub_one_of_pos hL
  linarith

lemma psi_hasDeriv (u : ℝ) (hu : 1 < u) : HasDerivAt psi (psi' u) u := by
  have hu0 : u ≠ 0 := by linarith
  have hL := L_pos u hu
  have hu2 : u + 1 / 2 ≠ 0 := by linarith
  have hM : 0 < Real.log (u + 1 / 2) := Real.log_pos (by linarith)
  have hD := D_pos (Real.log u) hL
  have hlog : HasDerivAt (fun y => Real.log y) (1 / u) u := (hasDerivAt_id' u).log hu0
  have h1 : HasDerivAt (fun y => (Real.log y)⁻¹) (-(1 / u) / Real.log u ^ 2) u :=
    hlog.inv hL.ne'
  have h2 : HasDerivAt (fun y => Real.log (Real.log (y + 1 / 2)))
      ((1 / (u + 1 / 2)) / Real.log (u + 1 / 2)) u := by
    have hin : HasDerivAt (fun y => Real.log (y + 1 / 2)) (1 / (u + 1 / 2)) u :=
      ((hasDerivAt_id' u).add_const (1 / 2)).log hu2
    exact hin.log hM.ne'
  have h3 : HasDerivAt (fun y => Real.log (Real.log y - Real.log (Real.log y)))
      ((1 / u - (1 / u) / Real.log u) / (Real.log u - Real.log (Real.log u))) u := by
    have hll : HasDerivAt (fun y => Real.log (Real.log y)) ((1 / u) / Real.log u) u :=
      hlog.log hL.ne'
    exact (hlog.sub hll).log hD.ne'
  unfold psi psi'
  exact (h1.add h2).sub h3

lemma psi'_nonpos (u : ℝ) (hu : 1 < u) : psi' u ≤ 0 := by
  have hu0 : 0 < u := by linarith
  have hL := L_pos u hu
  have hM : Real.log u ≤ Real.log (u + 1 / 2) := Real.log_le_log hu0 (by linarith)
  have hMpos : 0 < Real.log (u + 1 / 2) := by linarith
  have hD := D_pos (Real.log u) hL
  have e1 : (1 / (u + 1 / 2)) / Real.log (u + 1 / 2) ≤ (1 / u) / Real.log u := by
    rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hkey : Real.log (Real.log u) * (1 - Real.log u) ≤ 0 := by
    by_cases h1 : 1 ≤ Real.log u
    · have : 0 ≤ Real.log (Real.log u) := Real.log_nonneg h1
      nlinarith
    · push Not at h1
      have : Real.log (Real.log u) < 0 := Real.log_neg hL h1
      nlinarith
  have e2 : -(1 / u) / Real.log u ^ 2 + (1 / u) / Real.log u -
      (1 / u - (1 / u) / Real.log u) / (Real.log u - Real.log (Real.log u)) =
      (Real.log (Real.log u) * (1 - Real.log u)) / (u * Real.log u ^ 2 *
        (Real.log u - Real.log (Real.log u))) := by
    field_simp
    ring
  have e3 : (Real.log (Real.log u) * (1 - Real.log u)) / (u * Real.log u ^ 2 *
        (Real.log u - Real.log (Real.log u))) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hkey (by positivity)
  unfold psi'
  linarith

lemma psi_antitone : AntitoneOn psi (Set.Ici 2) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 2)
  · intro u hu
    exact (psi_hasDeriv u (by simp at hu; linarith)).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ici] at hu
    exact (psi_hasDeriv u (by simp at hu; linarith)).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Ici] at hu
    rw [(psi_hasDeriv u (by simp at hu; linarith)).deriv]
    exact psi'_nonpos u (by simp at hu; linarith)

lemma phi_le (η u : ℝ) (hη : 2 ≤ η) (hu : η ≤ u) :
    Real.exp (1 / Real.log u) / (Real.log u - Real.log (Real.log u)) ≤
      (Real.exp (1 / Real.log η) * Real.log (η + 1 / 2) /
        (Real.log η - Real.log (Real.log η))) / Real.log (u + 1 / 2) := by
  have h := psi_antitone (show η ∈ Set.Ici 2 from hη) (show u ∈ Set.Ici 2 from le_trans hη hu) hu
  have hLu := L_pos u (by linarith)
  have hLη := L_pos η (by linarith)
  have hDu := D_pos _ hLu
  have hDη := D_pos _ hLη
  have hMu : 0 < Real.log (u + 1 / 2) := Real.log_pos (by linarith)
  have hMη : 0 < Real.log (η + 1 / 2) := Real.log_pos (by linarith)
  have hexp := Real.exp_le_exp.mpr h
  unfold psi at hexp
  rw [Real.exp_sub, Real.exp_add, Real.exp_log hMu, Real.exp_log hDu, Real.exp_sub, Real.exp_add,
    Real.exp_log hMη, Real.exp_log hDη] at hexp
  rw [div_le_div_iff₀ hDu hDη] at hexp
  rw [div_div, div_le_div_iff₀ hDu (mul_pos hDη hMu)]
  calc Real.exp (1 / Real.log u) * ((Real.log η - Real.log (Real.log η)) * Real.log (u + 1 / 2))
      = Real.exp (Real.log u)⁻¹ * Real.log (u + 1 / 2) * (Real.log η - Real.log (Real.log η)) := by
        rw [one_div (Real.log u)]; ring
    _ ≤ Real.exp (Real.log η)⁻¹ * Real.log (η + 1 / 2) * (Real.log u - Real.log (Real.log u)) := hexp
    _ = Real.exp (1 / Real.log η) * Real.log (η + 1 / 2) * (Real.log u - Real.log (Real.log u)) := by
        rw [one_div (Real.log η)]

end L73Aux


namespace L73Aux

lemma reduce (n K t : ℕ) (hK : 2 ≤ K) (C : ℝ) (hC : 1 ≤ C) :
    ∑ ℓ ∈ Finset.range (n + 1), C ^ ℓ * (growthCount K n t ℓ : ℝ) ≤
      ((K - 1 : ℕ) : ℝ) * ((K - 1 : ℕ) : ℝ) ^ (t - 1) *
        ∑ ℓ ∈ Finset.range ((n + K - 2) / (K - 1) + 2),
          (C ^ (K - 1)) ^ ℓ * (growthCount 2 ((n + K - 2) / (K - 1)) t ℓ : ℝ) := by
  set K' := K - 1 with hK'
  have hK'1 : 1 ≤ K' := by omega
  set n' := (n + K - 2) / (K - 1) with hn'
  set g : ℕ → ℕ := fun ℓ' => (ℓ' + K' - 1) / K' with hg
  have hg1 : ∀ ℓ', ℓ' ≤ K' * g ℓ' ∧ K' * g ℓ' < ℓ' + K' := by
    intro ℓ'
    have h1 := Nat.div_add_mod (ℓ' + K' - 1) K'
    have h2 := Nat.mod_lt (ℓ' + K' - 1) (by omega : K' > 0)
    simp only [hg]
    generalize K' * ((ℓ' + K' - 1) / K') = P at h1 ⊢
    omega
  set F : ℕ → ℝ := fun ℓ => (C ^ K') ^ ℓ * ((K' : ℝ) ^ (t - 1) * (growthCount 2 n' t ℓ : ℝ)) with hF
  have hF0 : ∀ ℓ, 0 ≤ F ℓ := fun ℓ => by
    simp only [hF]
    have : (0 : ℝ) ≤ C ^ K' := by positivity
    positivity
  have hterm : ∀ ℓ' ∈ Finset.range (n + 1), C ^ ℓ' * (growthCount K n t ℓ' : ℝ) ≤ F (g ℓ') := by
    intro ℓ' _
    obtain ⟨h1, h2⟩ := hg1 ℓ'
    have hj : K' * g ℓ' - ℓ' ≤ K - 2 := by omega
    have h72 := lemma_7_2 n K hK (K' * g ℓ' - ℓ') hj t (g ℓ')
    have heq : (K - 1) * g ℓ' - (K' * g ℓ' - ℓ') = ℓ' := by
      rw [← hK']; omega
    rw [heq] at h72
    have h72' : (growthCount K n t ℓ' : ℝ) ≤ (K' : ℝ) ^ (t - 1) * (growthCount 2 n' t (g ℓ') : ℝ) := by
      exact_mod_cast h72
    have hpow : C ^ ℓ' ≤ (C ^ K') ^ (g ℓ') := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hC h1
    simp only [hF]
    exact mul_le_mul hpow h72' (by positivity) (by positivity)
  have hfib : ∀ ℓ, ((Finset.range (n + 1)).filter (fun ℓ' => g ℓ' = ℓ)).card ≤ K' := by
    intro ℓ
    calc ((Finset.range (n + 1)).filter (fun ℓ' => g ℓ' = ℓ)).card
        ≤ ((Finset.range K').image (fun j => K' * ℓ - j)).card := by
          apply Finset.card_le_card
          intro ℓ' hℓ'
          rw [Finset.mem_filter] at hℓ'
          rw [Finset.mem_image]
          obtain ⟨h1, h2⟩ := hg1 ℓ'
          rw [hℓ'.2] at h1 h2
          refine ⟨K' * ℓ - ℓ', ?_, ?_⟩
          · rw [Finset.mem_range]; omega
          · omega
      _ ≤ (Finset.range K').card := Finset.card_image_le
      _ = K' := Finset.card_range _
  have himg : (Finset.range (n + 1)).image g ⊆ Finset.range (n' + 2) := by
    intro ℓ hℓ
    rw [Finset.mem_image] at hℓ
    obtain ⟨ℓ', hℓ', rfl⟩ := hℓ
    rw [Finset.mem_range] at hℓ' ⊢
    have : g ℓ' ≤ n' := by
      simp only [hg, hn']
      apply Nat.div_le_div_right
      omega
    omega
  calc ∑ ℓ ∈ Finset.range (n + 1), C ^ ℓ * (growthCount K n t ℓ : ℝ)
      ≤ ∑ ℓ' ∈ Finset.range (n + 1), F (g ℓ') := Finset.sum_le_sum hterm
    _ = ∑ ℓ ∈ (Finset.range (n + 1)).image g,
          ((Finset.range (n + 1)).filter (fun ℓ' => g ℓ' = ℓ)).card • F ℓ :=
        Finset.sum_comp F g
    _ ≤ ∑ ℓ ∈ (Finset.range (n + 1)).image g, (K' : ℝ) * F ℓ := by
        apply Finset.sum_le_sum
        intro ℓ _
        rw [nsmul_eq_mul]
        have := hfib ℓ
        have : (((Finset.range (n + 1)).filter (fun ℓ' => g ℓ' = ℓ)).card : ℝ) ≤ (K' : ℝ) := by
          exact_mod_cast this
        exact mul_le_mul_of_nonneg_right this (hF0 ℓ)
    _ ≤ ∑ ℓ ∈ Finset.range (n' + 2), (K' : ℝ) * F ℓ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg himg
        intro ℓ _ _
        exact mul_nonneg (by positivity) (hF0 ℓ)
    _ = (K' : ℝ) * (K' : ℝ) ^ (t - 1) *
          ∑ ℓ ∈ Finset.range (n' + 2), (C ^ K') ^ ℓ * (growthCount 2 n' t ℓ : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ℓ _
        simp only [hF]
        ring

end L73Aux

open L73Aux in
/-- **Theorem 7.3 (Bound on weighted partial sums of numbers of valid growth sets).**
arXiv:2602.13386v2, Theorem 7.3, pp. 18-19.

On the `n`-vertex `K`-uniform hypergraph on the line (`K ≥ 2`), for every real `C ≥ 1`, every real
`η ≥ 2` and every size `t` with `t ≥ η C^{K-1}`,
`∑_{ℓ=0}^n C^ℓ P_{t,ℓ} ≤ t! (α_η (K - 1) / log(t / C^{K-1} + 1/2))^t`, where
`α_η = e^{1/log η} log(η + 1/2) / (log η - log log η)` (natural logarithms). -/
theorem solution (n K : ℕ) (hK : 2 ≤ K) (C η : ℝ) (hC : 1 ≤ C) (hη : 2 ≤ η) (t : ℕ)
    (ht : η * C ^ (K - 1) ≤ (t : ℝ)) :
    ∑ ℓ ∈ Finset.range (n + 1), C ^ ℓ * (growthCount K n t ℓ : ℝ) ≤
      (t ! : ℝ) *
        ((Real.exp (1 / Real.log η) * Real.log (η + 1 / 2) /
              (Real.log η - Real.log (Real.log η))) * ((K : ℝ) - 1) /
            Real.log ((t : ℝ) / C ^ (K - 1) + 1 / 2)) ^ t := by
  set C' := C ^ (K - 1) with hC'
  have hC'1 : 1 ≤ C' := one_le_pow₀ hC
  have hC'0 : 0 < C' := by linarith
  have ht2 : (2 : ℝ) ≤ t := by nlinarith
  have ht1 : 1 ≤ t := by
    have : (1 : ℝ) ≤ t := by linarith
    exact_mod_cast this
  set u := (t : ℝ) / C' with hu
  have hηu : η ≤ u := by rw [hu, le_div_iff₀ hC'0]; linarith
  have hu1 : 1 < u := by linarith
  have hu0 : 0 < u := by linarith
  set L := Real.log u with hL
  have hL0 : 0 < L := L_pos u hu1
  set z := L - Real.log L with hz
  have hz0 : 0 < z := D_pos L hL0
  have hred := reduce n K t hK C hC
  have hser := series_bound ((n + K - 2) / (K - 1)) t ht1 C' z hC'0.le hz0
  have hez : C' * Real.exp z = t / L := by
    rw [hz, Real.exp_sub, Real.exp_log hu0, Real.exp_log hL0, hu]
    field_simp
  have hexp : Real.exp (C' * Real.exp z) = Real.exp (1 / L) ^ t := by
    rw [hez, ← Real.exp_nat_mul]
    congr 1
    field_simp
  have hphi := phi_le η u hη hηu
  have hK1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hK0 : (0 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  set Θ := Real.exp (1 / Real.log η) * Real.log (η + 1 / 2) /
    (Real.log η - Real.log (Real.log η)) with hΘ
  have hpowK : ((K - 1 : ℕ) : ℝ) * ((K - 1 : ℕ) : ℝ) ^ (t - 1) = ((K : ℝ) - 1) ^ t := by
    rw [hK1, ← pow_succ']
    congr 1
    omega
  have hstep : Real.exp (1 / L) / z ≤ Θ / Real.log (u + 1 / 2) := hphi
  have hz' : (0 : ℝ) ≤ Real.exp (1 / L) / z := by positivity
  calc ∑ ℓ ∈ Finset.range (n + 1), C ^ ℓ * (growthCount K n t ℓ : ℝ)
      ≤ ((K : ℝ) - 1) ^ t * ∑ ℓ ∈ Finset.range ((n + K - 2) / (K - 1) + 2),
          C' ^ ℓ * (growthCount 2 ((n + K - 2) / (K - 1)) t ℓ : ℝ) := by
        rw [← hpowK]; exact hred
    _ ≤ ((K : ℝ) - 1) ^ t * ((t ! : ℝ) * Real.exp (C' * Real.exp z) / z ^ t) := by
        gcongr
    _ = ((K : ℝ) - 1) ^ t * ((t ! : ℝ) * (Real.exp (1 / L) / z) ^ t) := by
        rw [hexp, div_pow]
        ring
    _ ≤ ((K : ℝ) - 1) ^ t * ((t ! : ℝ) * (Θ / Real.log (u + 1 / 2)) ^ t) := by
        gcongr
    _ = (t ! : ℝ) * (Θ * ((K : ℝ) - 1) / Real.log ((t : ℝ) / C ^ (K - 1) + 1 / 2)) ^ t := by
        rw [← hC', ← hu]
        rw [show Θ * ((K : ℝ) - 1) / Real.log (u + 1 / 2) = (Θ / Real.log (u + 1 / 2)) * ((K : ℝ) - 1) by
          ring, mul_pow]
        ring
