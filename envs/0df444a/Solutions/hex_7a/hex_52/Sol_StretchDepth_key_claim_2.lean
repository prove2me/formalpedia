-- Prove2me | solution 1 for StretchDepth.key_claim_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:52:36.811386+00:00
-- url     : https://prove2.me/submissions/a102393b-f273-4d1f-b8e3-3da60d5943af

import Mathlib
import Definitions.hex_3b.hex_e8.Def_StretchDepth_IsConstruction
import Definitions.hex_74.hex_4a.Def_StretchDepth_crit

set_option autoImplicit false

namespace KC2
open StretchDepth
open Classical

theorem wt_insert {n : ℕ} (p : ℝ) (w : Bits n) (t : Finset (Bits n)) (hw : w ∉ t) :
    p * setWeight p t = (1 - p) * setWeight p (insert w t) := by
  unfold setWeight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
  rw [if_neg hw, if_pos (Finset.mem_insert_self w t)]
  have : ∏ x ∈ Finset.univ.erase w, (if x ∈ t then p else 1 - p) =
      ∏ x ∈ Finset.univ.erase w, (if x ∈ insert w t then p else 1 - p) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    simp only [Finset.mem_insert, Finset.ne_of_mem_erase hx, false_or]
  rw [this]; ring

theorem wt_nonneg {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (Bits n)) :
    0 ≤ setWeight p S := by
  unfold setWeight
  refine Finset.prod_nonneg fun x _ => ?_
  split_ifs <;> linarith

theorem wt_sum {n : ℕ} (p : ℝ) : ∑ S : Finset (Bits n), setWeight p S = 1 := by
  classical
  have h := Finset.prod_add (fun _ : Bits n => p) (fun _ => 1 - p) Finset.univ
  simp only [add_sub_cancel, Finset.prod_const_one] at h
  rw [h, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold setWeight
  rw [Finset.prod_ite]
  congr 2
  · ext x; simp
  · ext x; simp

theorem planted_sum {n : ℕ} (p : ℝ) (w : Bits n) (h : Finset (Bits n) → ℝ) :
    p * ∑ S : Finset (Bits n), setWeight p S * h (insert w S) =
      ∑ S : Finset (Bits n), setWeight p S * (if w ∈ S then h S else 0) := by
  have hu : (Finset.univ : Finset (Finset (Bits n))) =
      (insert w (Finset.univ.erase w)).powerset := by
    rw [Finset.insert_erase (Finset.mem_univ w), Finset.powerset_univ]
  have hw : w ∉ Finset.univ.erase w := Finset.notMem_erase w _
  rw [hu, Finset.sum_powerset_insert hw, Finset.sum_powerset_insert hw, mul_add,
    Finset.mul_sum, Finset.mul_sum]
  have hnt : ∀ t ∈ (Finset.univ.erase w).powerset, w ∉ t :=
    fun t ht hwt => hw (Finset.mem_powerset.1 ht hwt)
  rw [Finset.sum_congr rfl (fun t ht => show setWeight p t * (if w ∈ t then h t else 0) = 0 by
      rw [if_neg (hnt t ht), mul_zero]), Finset.sum_const_zero, zero_add,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.insert_idem, if_pos (Finset.mem_insert_self w t)]
  have := wt_insert p w t (hnt t ht)
  linear_combination h (insert w t) * this

theorem subset_prob {n : ℕ} (p : ℝ) (C : Finset (Bits n)) :
    ∑ S : Finset (Bits n), setWeight p S * (if C ⊆ S then (1 : ℝ) else 0) = p ^ C.card := by
  induction C using Finset.induction_on with
  | empty => simp [wt_sum]
  | insert w C hw ih =>
    rw [Finset.card_insert_of_notMem hw, pow_succ, ← ih, mul_comm]
    have e : ∑ S : Finset (Bits n), setWeight p S * (if C ⊆ S then (1 : ℝ) else 0) =
        ∑ S : Finset (Bits n), setWeight p S * (if C ⊆ insert w S then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun S _ => ?_
      congr 1
      refine if_congr ?_ rfl rfl
      exact (Finset.subset_insert_iff_of_notMem hw).symm
    rw [e, planted_sum p w (fun S => if C ⊆ S then (1 : ℝ) else 0)]
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    by_cases h1 : w ∈ S
    · by_cases h2 : C ⊆ S
      · rw [if_pos h1, if_pos h2, if_pos (Finset.insert_subset h1 h2)]
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 ((Finset.subset_insert w C).trans h))]
    · rw [if_neg h1, if_neg (fun h => h1 (h (Finset.mem_insert_self w C)))]

theorem exact_prob {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (L : List (Bits n))
    (hL : L.Nodup) (k : ℕ) :
    ∑ S : Finset (Bits n), setWeight p S *
      (if (L.filter (fun w => decide (w ∈ S))).length = k then (1 : ℝ) else 0) ≤
      (L.length.choose k : ℝ) * p ^ k := by
  have hpt : ∀ S : Finset (Bits n),
      (if (L.filter (fun w => decide (w ∈ S))).length = k then (1 : ℝ) else 0) ≤
        ∑ C ∈ Finset.powersetCard k L.toFinset, (if C ⊆ S then (1 : ℝ) else 0) := by
    intro S
    split_ifs with h
    · have hnd : (L.filter (fun w => decide (w ∈ S))).Nodup := hL.filter _
      have hmem : (L.filter (fun w => decide (w ∈ S))).toFinset ∈
          Finset.powersetCard k L.toFinset := by
        rw [Finset.mem_powersetCard]
        refine ⟨fun w hw => ?_, by rw [List.toFinset_card_of_nodup hnd, h]⟩
        simp only [List.mem_toFinset, List.mem_filter] at hw ⊢
        exact hw.1
      have hsub : (L.filter (fun w => decide (w ∈ S))).toFinset ⊆ S := by
        intro w hw
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hw
        exact hw.2
      calc (1 : ℝ) = (if (L.filter (fun w => decide (w ∈ S))).toFinset ⊆ S then (1 : ℝ) else 0) :=
            (if_pos hsub).symm
        _ ≤ _ := Finset.single_le_sum (f := fun C => if C ⊆ S then (1 : ℝ) else 0)
            (fun C _ => by split_ifs <;> norm_num) hmem
    · exact Finset.sum_nonneg fun C _ => by split_ifs <;> norm_num
  calc _ ≤ ∑ S : Finset (Bits n), setWeight p S *
        ∑ C ∈ Finset.powersetCard k L.toFinset, (if C ⊆ S then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hpt S) (wt_nonneg p hp0 hp1 S)
    _ = ∑ C ∈ Finset.powersetCard k L.toFinset, ∑ S : Finset (Bits n),
          setWeight p S * (if C ⊆ S then (1 : ℝ) else 0) := by
        simp only [Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ C ∈ Finset.powersetCard k L.toFinset, p ^ k := by
        refine Finset.sum_congr rfl fun C hC => ?_
        rw [subset_prob, (Finset.mem_powersetCard.1 hC).2]
    _ = (L.length.choose k : ℝ) * p ^ k := by
        rw [Finset.sum_const, Finset.card_powersetCard, List.toFinset_card_of_nodup hL,
          nsmul_eq_mul]

theorem queries_congr {n N M : ℕ} (G G' : Bits n → Bits N) (t : RoundTree n N M)
    (h : ∀ w ∈ (queriesOf G t).flatten, G' w = G w) :
    queriesOf G' t = queriesOf G t ∧ run G' t = run G t := by
  induction t with
  | output y => exact ⟨rfl, rfl⟩
  | round ws k ih =>
    simp only [queriesOf, List.flatten_cons, List.mem_append] at h
    have hans : (fun i : Fin ws.length => G' (ws.get i)) = fun i => G (ws.get i) := by
      funext i; exact h _ (Or.inl (List.get_mem ws i))
    simp only [queriesOf, run]
    rw [hans]
    obtain ⟨h1, h2⟩ := ih _ (fun w hw => h w (Or.inr hw))
    exact ⟨by rw [h1], h2⟩

/-- The free set of a partial assignment. -/
noncomputable def fr {n N : ℕ} (ρ : PartialAssign n N) : Finset (Bits n) :=
  Finset.univ.filter fun w => ρ w = none

theorem class_size {n N M : ℕ} (ρ : PartialAssign n N) (t : RoundTree n N M) (k : ℕ)
    (G0 : Bits n → Bits N) (h0 : Extends G0 ρ) (hk : critTotal ρ G0 t = k) :
    (2 ^ N) ^ ((fr ρ).card - k) ≤
      (Finset.univ.filter fun G : Bits n → Bits N =>
        (Extends G ρ ∧ critTotal ρ G t = k) ∧ run G t = run G0 t).card := by
  set Qf := (queriesOf G0 t).flatten.filter fun w => ρ w = none with hQf
  set D := fr ρ \ Qf.toFinset with hDdef
  have hD : (fr ρ).card - k ≤ D.card := by
    have h1 := Finset.le_card_sdiff Qf.toFinset (fr ρ)
    rw [← hDdef] at h1
    have h2 := List.toFinset_card_le Qf
    have h3 : Qf.length = k := hk
    omega
  let Φ : (D → Bits N) → (Bits n → Bits N) := fun φ w => if h : w ∈ D then φ ⟨w, h⟩ else G0 w
  have hΦ : ∀ φ w, w ∉ D → Φ φ w = G0 w := fun φ w h => dif_neg h
  have hinj : Function.Injective Φ := by
    intro φ ψ h
    funext ⟨w, hw⟩
    have := congrFun h w
    simpa [Φ, hw] using this
  have hmem : ∀ φ, Φ φ ∈ (Finset.univ.filter fun G : Bits n → Bits N =>
        (Extends G ρ ∧ critTotal ρ G t = k) ∧ run G t = run G0 t) := by
    intro φ
    have hQ : ∀ w ∈ (queriesOf G0 t).flatten, Φ φ w = G0 w := by
      intro w hw
      apply hΦ
      intro hd
      rw [Finset.mem_sdiff] at hd
      apply hd.2
      have hf : ρ w = none := by simpa [fr] using hd.1
      rw [List.mem_toFinset, hQf, List.mem_filter]
      exact ⟨hw, by simp [hf]⟩
    obtain ⟨e1, e2⟩ := queries_congr G0 (Φ φ) t hQ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨?_, ?_⟩, e2⟩
    · intro w z hz
      rw [hΦ]
      · exact h0 w z hz
      · intro hd
        have := (Finset.mem_sdiff.1 hd).1
        simp [fr, hz] at this
    · unfold critTotal; rw [e1]; exact hk
  calc (2 ^ N) ^ ((fr ρ).card - k) ≤ (2 ^ N) ^ D.card := Nat.pow_le_pow_right (by positivity) hD
    _ = Fintype.card (D → Bits N) := by
        rw [Fintype.card_fun, Fintype.card_coe]; congr 1; simp [Bits]
    _ = (Finset.univ.image Φ).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ _ := Finset.card_le_card (by
        intro G hG
        obtain ⟨φ, -, rfl⟩ := Finset.mem_image.1 hG
        exact hmem φ)

theorem Y_bound {n N M : ℕ} (ρ : PartialAssign n N) (t : RoundTree n N M) (k : ℕ) :
    (Y ρ t k).card * (2 ^ N) ^ ((fr ρ).card - k) ≤
      (Finset.univ.filter fun G : Bits n → Bits N => Extends G ρ ∧ critTotal ρ G t = k).card := by
  have hmap : ∀ G ∈ (Finset.univ.filter fun G : Bits n → Bits N =>
      Extends G ρ ∧ critTotal ρ G t = k), run G t ∈ Y ρ t k := by
    intro G hG
    have := (Finset.mem_filter.1 hG).2
    simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨G, this.1, this.2, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun y hy => ?_
  simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hy
  obtain ⟨G0, h0, hk, rfl⟩ := hy
  rw [Finset.filter_filter]
  exact class_size ρ t k G0 h0 hk

theorem reindex {n N : ℕ} (G : Bits n → Bits N) (A : PartialAssign n N → ℝ) :
    ∑ ρ : PartialAssign n N, (if Extends G ρ then A ρ else 0) =
      ∑ S : Finset (Bits n), A (freeOn G S) := by
  rw [← Finset.sum_filter]
  have hl : ∀ ρ : PartialAssign n N, Extends G ρ → freeOn G (fr ρ) = ρ := by
    intro ρ hE
    funext w
    cases h : ρ w with
    | none => simp [freeOn, fr, h]
    | some z => simp [freeOn, fr, h, hE w z h]
  refine Finset.sum_bij' (fun ρ _ => fr ρ) (fun S _ => freeOn G S) (fun _ _ => Finset.mem_univ _)
    ?_ ?_ ?_ ?_
  · intro S _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro w z h
    unfold freeOn at h
    split_ifs at h
    exact (Option.some.inj h)
  · intro ρ hρ
    exact hl ρ (Finset.mem_filter.1 hρ).2
  · intro S _
    ext w
    simp [fr, freeOn]
  · intro ρ hρ
    rw [hl ρ (Finset.mem_filter.1 hρ).2]

theorem rw_freeOn {n N : ℕ} (p : ℝ) (G : Bits n → Bits N) (S : Finset (Bits n)) :
    restrWeight p (freeOn G S) * ((2 : ℝ) ^ N) ^ (Fintype.card (Bits n) - S.card) =
      setWeight p S := by
  have e : Finset.univ.filter (fun w => w ∉ S) = Sᶜ := by ext; simp
  have h1 : ∏ w : Bits n, (if w ∈ S then (1 : ℝ) else 2 ^ N) =
      ((2 : ℝ) ^ N) ^ (Fintype.card (Bits n) - S.card) := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, e, Finset.card_compl]
  unfold restrWeight setWeight
  rw [← h1, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  by_cases h : w ∈ S
  · simp [freeOn, h]
  · simp [freeOn, h]

theorem crit_freeOn {n N M : ℕ} (G : Bits n → Bits N) (S : Finset (Bits n))
    (t : RoundTree n N M) :
    critTotal (freeOn G S) G t =
      ((queriesOf G t).flatten.filter (fun w => decide (w ∈ S))).length := by
  unfold critTotal
  congr 1
  refine List.filter_congr fun w _ => ?_
  by_cases h : w ∈ S <;> simp [freeOn, h]

theorem rw_nonneg {n N : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : PartialAssign n N) :
    0 ≤ restrWeight p ρ := by
  unfold restrWeight
  refine Finset.prod_nonneg fun w _ => ?_
  split_ifs
  · exact hp0
  · exact div_nonneg (sub_nonneg.2 hp1) (by positivity)

theorem main {n N M : ℕ} (t : RoundTree n N M) (q k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : ∀ G : Bits n → Bits N, (queriesOf G t).flatten.length ≤ q)
    (hnd : ∀ G : Bits n → Bits N, (queriesOf G t).flatten.Nodup) :
    expRho p (fun ρ : PartialAssign n N => ((Y ρ t k).card : ℝ)) ≤
      ((2 : ℝ) ^ N) ^ k * ((q : ℝ) * p) ^ k := by
  have hc : (0 : ℝ) < 2 ^ N := by positivity
  unfold expRho
  -- step 1
  have h1 : ∀ ρ : PartialAssign n N, restrWeight p ρ * ((Y ρ t k).card : ℝ) ≤
      ∑ G : Bits n → Bits N, (if Extends G ρ ∧ critTotal ρ G t = k then
        restrWeight p ρ / ((2 : ℝ) ^ N) ^ ((fr ρ).card - k) else 0) := by
    intro ρ
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hY : ((Y ρ t k).card : ℝ) * ((2 : ℝ) ^ N) ^ ((fr ρ).card - k) ≤
        ((Finset.univ.filter fun G : Bits n → Bits N =>
          Extends G ρ ∧ critTotal ρ G t = k).card : ℝ) := by
      exact_mod_cast Y_bound ρ t k
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ N) ^ ((fr ρ).card - k) := by positivity
    have : ((Y ρ t k).card : ℝ) ≤ ((Finset.univ.filter fun G : Bits n → Bits N =>
          Extends G ρ ∧ critTotal ρ G t = k).card : ℝ) / ((2 : ℝ) ^ N) ^ ((fr ρ).card - k) := by
      rw [le_div_iff₀ hpos]; exact hY
    calc restrWeight p ρ * ((Y ρ t k).card : ℝ) ≤ restrWeight p ρ * _ :=
          mul_le_mul_of_nonneg_left this (rw_nonneg p hp0 hp1 ρ)
      _ = _ := by ring
  -- per (G, S) term
  have h4 : ∀ (G : Bits n → Bits N) (S : Finset (Bits n)),
      (if critTotal (freeOn G S) G t = k then
        restrWeight p (freeOn G S) / ((2 : ℝ) ^ N) ^ ((fr (freeOn G S)).card - k) else 0) =
      ((2 : ℝ) ^ N) ^ k / ((2 : ℝ) ^ N) ^ Fintype.card (Bits n) * (setWeight p S *
        (if ((queriesOf G t).flatten.filter (fun w => decide (w ∈ S))).length = k
          then (1 : ℝ) else 0)) := by
    intro G S
    rw [crit_freeOn]
    split_ifs with h
    · have hfr : fr (freeOn G S) = S := by ext w; simp [fr, freeOn]
      have hkS : k ≤ S.card := by
        rw [← h, ← List.toFinset_card_of_nodup ((hnd G).filter _)]
        refine Finset.card_le_card fun w hw => ?_
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hw
        exact hw.2
      have hS : S.card ≤ Fintype.card (Bits n) := Finset.card_le_univ S
      rw [hfr, ← rw_freeOn p G S, mul_one]
      have e : ((2 : ℝ) ^ N) ^ Fintype.card (Bits n) =
          ((2 : ℝ) ^ N) ^ (Fintype.card (Bits n) - S.card) * ((2 : ℝ) ^ N) ^ (S.card - k) *
            ((2 : ℝ) ^ N) ^ k := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [e]
      field_simp
    · simp
  have h5 : ∀ G : Bits n → Bits N, ∑ S : Finset (Bits n), setWeight p S *
        (if ((queriesOf G t).flatten.filter (fun w => decide (w ∈ S))).length = k
          then (1 : ℝ) else 0) ≤ ((q : ℝ) * p) ^ k := by
    intro G
    refine (exact_prob p hp0 hp1 _ (hnd G) k).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := (Nat.choose_le_choose k (hq G)).trans (Nat.choose_le_pow q k)
    exact_mod_cast this
  have hcard : ((Fintype.card (Bits n → Bits N) : ℕ) : ℝ) =
      ((2 : ℝ) ^ N) ^ Fintype.card (Bits n) := by
    rw [Fintype.card_fun]; push_cast; congr 1; simp [Bits]
  calc ∑ ρ : PartialAssign n N, restrWeight p ρ * ((Y ρ t k).card : ℝ)
      ≤ ∑ ρ : PartialAssign n N, ∑ G : Bits n → Bits N,
        (if Extends G ρ ∧ critTotal ρ G t = k then
          restrWeight p ρ / ((2 : ℝ) ^ N) ^ ((fr ρ).card - k) else 0) :=
        Finset.sum_le_sum fun ρ _ => h1 ρ
    _ = ∑ G : Bits n → Bits N, ∑ ρ : PartialAssign n N,
        (if Extends G ρ then (if critTotal ρ G t = k then
          restrWeight p ρ / ((2 : ℝ) ^ N) ^ ((fr ρ).card - k) else 0) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun G _ => Finset.sum_congr rfl fun ρ _ => ?_
        rw [ite_and]
    _ = ∑ G : Bits n → Bits N, ∑ S : Finset (Bits n),
        ((2 : ℝ) ^ N) ^ k / ((2 : ℝ) ^ N) ^ Fintype.card (Bits n) * (setWeight p S *
          (if ((queriesOf G t).flatten.filter (fun w => decide (w ∈ S))).length = k
            then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun G _ => ?_
        rw [reindex G (fun ρ => if critTotal ρ G t = k then
          restrWeight p ρ / ((2 : ℝ) ^ N) ^ ((fr ρ).card - k) else 0)]
        exact Finset.sum_congr rfl fun S _ => h4 G S
    _ ≤ ∑ G : Bits n → Bits N,
        ((2 : ℝ) ^ N) ^ k / ((2 : ℝ) ^ N) ^ Fintype.card (Bits n) * ((q : ℝ) * p) ^ k := by
        refine Finset.sum_le_sum fun G _ => ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (h5 G) (by positivity)
    _ = ((2 : ℝ) ^ N) ^ k * ((q : ℝ) * p) ^ k := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        field_simp

end KC2

open StretchDepth KC2 in
theorem solution {n N m M : ℕ} (hN : n < N) (q d : ℕ) (hq : 1 ≤ q) (hd : 1 ≤ d) (s : ℝ)
    (hs : 1 ≤ s) (hqs : (q : ℝ) * s < 2 ^ n) (H : Bits m → RoundTree n N M)
    (hH : IsConstruction H q d) (hNR : NoRepeat H) (x : Bits m) (k : ℕ) (hk : k ≤ q) :
    expRho (s / 2 ^ n) (fun ρ : PartialAssign n N => ((Y ρ (H x) k).card : ℝ)) ≤
      (2 : ℝ) ^ (((N : ℝ) - ell n q s) * k) := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hs0 : 0 < s := by linarith
  have hsn : s < 2 ^ n := by nlinarith
  have hp0 : 0 ≤ s / 2 ^ n := by positivity
  have hp1 : s / 2 ^ n ≤ 1 := by rw [div_le_one h2n]; exact hsn.le
  have hm := main (H x) q k (s / 2 ^ n) hp0 hp1 (fun G => (hH G x).1) (fun G => hNR G x)
  refine hm.trans (le_of_eq ?_)
  have hqs0 : (0 : ℝ) < q * s := by positivity
  have hX : (2 : ℝ) ^ ((N : ℝ) - ell n q s) = 2 ^ N * ((q : ℝ) * s) / 2 ^ n := by
    unfold ell
    rw [show (N : ℝ) - ((n : ℝ) - Real.logb 2 ((q : ℝ) * s)) =
      (N : ℝ) - n + Real.logb 2 ((q : ℝ) * s) by ring]
    rw [Real.rpow_add (by norm_num), Real.rpow_sub (by norm_num), Real.rpow_natCast,
      Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) hqs0]
    ring
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast, hX, ← mul_pow]
  congr 1
  ring
