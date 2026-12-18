-- Prove2me | solution 1 for ThermalShadow.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:02:37.046468+00:00
-- url     : https://prove2.me/submissions/61bb7bb1-92d3-4b75-ab39-eb2292919b90

import Mathlib
import Definitions.hex_a7.hex_6e.Def_ThermalShadow_SubsetSampling

open ThermalShadow

namespace L6T

variable {n m : ℕ}

/-- the bins -/
def Bn (bin : (Fin n → Bool) → Fin m) (i : Fin m) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun b => bin b = i

/-- swapping two points of the same bin preserves validity -/
lemma swap_valid (K : ℕ) (bin : (Fin n → Bool) → Fin m) (cnt : Fin m → ℕ)
    (z z' : Fin n → Bool) (hzz : bin z = bin z') (I : Finset (Fin n → Bool))
    (hI : I ∈ validSubsets K bin cnt) :
    I.map (Equiv.swap z z').toEmbedding ∈ validSubsets K bin cnt := by
  classical
  unfold validSubsets at hI ⊢
  rw [Finset.mem_filter] at hI ⊢
  obtain ⟨-, hcard, hbins⟩ := hI
  have hbin : ∀ x, bin (Equiv.swap z z' x) = bin x := by
    intro x
    rcases eq_or_ne x z with rfl | hxz
    · rw [Equiv.swap_apply_left, hzz]
    rcases eq_or_ne x z' with rfl | hxz'
    · rw [Equiv.swap_apply_right, hzz]
    · rw [Equiv.swap_apply_of_ne_of_ne hxz hxz']
  refine ⟨Finset.mem_univ _, by rw [Finset.card_map, hcard], fun i => ?_⟩
  rw [← hbins i, Finset.filter_map, Finset.card_map]
  congr 1
  ext x
  simp [hbin]

lemma count_swap (K : ℕ) (bin : (Fin n → Bool) → Fin m) (cnt : Fin m → ℕ)
    (Y : Finset (Fin n → Bool)) (z z' : Fin n → Bool) (hzz : bin z = bin z') (hz : z ∉ Y)
    (hz' : z' ∉ Y) :
    ((validSubsets K bin cnt).filter (fun I => Y ⊆ I ∧ z ∈ I)).card =
      ((validSubsets K bin cnt).filter (fun I => Y ⊆ I ∧ z' ∈ I)).card := by
  classical
  apply Finset.card_nbij' (fun I => I.map (Equiv.swap z z').toEmbedding)
    (fun I => I.map (Equiv.swap z z').toEmbedding)
  · intro I hI
    rw [Finset.mem_coe, Finset.mem_filter] at hI ⊢
    obtain ⟨hv, hY, hzI⟩ := hI
    refine ⟨swap_valid K bin cnt z z' hzz I hv, ?_, ?_⟩
    · intro y hy
      rw [Finset.mem_map]
      refine ⟨y, hY hy, ?_⟩
      simp only [Equiv.coe_toEmbedding]
      exact Equiv.swap_apply_of_ne_of_ne (fun h => hz (h ▸ hy)) (fun h => hz' (h ▸ hy))
    · rw [Finset.mem_map]
      exact ⟨z, hzI, by simp⟩
  · intro I hI
    rw [Finset.mem_coe, Finset.mem_filter] at hI ⊢
    obtain ⟨hv, hY, hzI⟩ := hI
    refine ⟨swap_valid K bin cnt z z' hzz I hv, ?_, ?_⟩
    · intro y hy
      rw [Finset.mem_map]
      refine ⟨y, hY hy, ?_⟩
      simp only [Equiv.coe_toEmbedding]
      exact Equiv.swap_apply_of_ne_of_ne (fun h => hz (h ▸ hy)) (fun h => hz' (h ▸ hy))
    · rw [Finset.mem_map]
      exact ⟨z', hzI, by simp⟩
  · intro I _
    ext x
    simp [Finset.mem_map, Equiv.swap_apply_self]
  · intro I _
    ext x
    simp [Finset.mem_map, Equiv.swap_apply_self]

lemma key_step (K : ℕ) (bin : (Fin n → Bool) → Fin m) (cnt : Fin m → ℕ)
    (Y : Finset (Fin n → Bool)) (z : Fin n → Bool) (hz : z ∉ Y) :
    (((validSubsets K bin cnt).filter (fun I => Y ⊆ I ∧ z ∈ I)).card : ℝ) * (Bn bin (bin z)).card ≤
      (((validSubsets K bin cnt).filter (fun I => Y ⊆ I)).card : ℝ) * cnt (bin z) := by
  classical
  set i := bin z with hi
  set V := validSubsets K bin cnt with hV
  set T := Bn bin i \ Y with hT
  set c := (V.filter (fun I => Y ⊆ I ∧ z ∈ I)).card with hc
  set N := (V.filter (fun I => Y ⊆ I)).card with hN
  set k := (Y.filter (fun b => bin b = i)).card with hk
  have hzT : z ∈ T := by
    rw [hT, Finset.mem_sdiff]
    exact ⟨by simp [Bn, hi], hz⟩
  -- every point of `T` is contained in the same number of valid supersets of `Y`
  have hconst : ∀ z' ∈ T, (V.filter (fun I => Y ⊆ I ∧ z' ∈ I)).card = c := by
    intro z' hz'
    rw [hT, Finset.mem_sdiff] at hz'
    have hb : bin z = bin z' := by
      have := hz'.1
      simp only [Bn, Finset.mem_filter, Finset.mem_univ, true_and] at this
      rw [this]
    exact (count_swap K bin cnt Y z z' hb hz hz'.2).symm
  -- double counting
  have hdc : ∑ z' ∈ T, (V.filter (fun I => Y ⊆ I ∧ z' ∈ I)).card =
      ∑ I ∈ V.filter (fun I => Y ⊆ I), (T ∩ I).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro I _
    by_cases hYI : Y ⊆ I
    · simp only [hYI, true_and, if_true]
      rw [Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul, mul_one]
    · simp [hYI]
  have hTI : ∀ I ∈ V.filter (fun I => Y ⊆ I), (T ∩ I).card + k = cnt i := by
    intro I hI
    rw [Finset.mem_filter] at hI
    obtain ⟨hIV, hYI⟩ := hI
    have hIV' := hIV
    rw [hV, validSubsets, Finset.mem_filter] at hIV'
    have hcnt := hIV'.2.2 i
    rw [← hcnt]
    have hsplit : I.filter (fun b => bin b = i) = (T ∩ I) ∪ Y.filter (fun b => bin b = i) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, hT, Finset.mem_sdiff, Bn,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxI, hxb⟩
        by_cases hxY : x ∈ Y
        · right; exact ⟨hxY, hxb⟩
        · left; exact ⟨⟨hxb, hxY⟩, hxI⟩
      · rintro (⟨⟨hxb, -⟩, hxI⟩ | ⟨hxY, hxb⟩)
        · exact ⟨hxI, hxb⟩
        · exact ⟨hYI hxY, hxb⟩
    rw [hsplit, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_inter, hT, Finset.mem_sdiff] at hx1
    rw [Finset.mem_filter] at hx2
    exact hx1.1.2 hx2.1
  have hTcard : T.card + k = (Bn bin i).card := by
    have hsub : Y.filter (fun b => bin b = i) ⊆ Bn bin i := by
      intro x hx
      rw [Finset.mem_filter] at hx
      simp [Bn, hx.2]
    have : T = Bn bin i \ Y.filter (fun b => bin b = i) := by
      ext x
      simp only [hT, Finset.mem_sdiff, Finset.mem_filter, Bn, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hb, hY⟩; exact ⟨hb, fun h => hY h.1⟩
      · rintro ⟨hb, h⟩; exact ⟨hb, fun hY => h ⟨hY, hb⟩⟩
    rw [this, Finset.card_sdiff_of_subset hsub]
    have := Finset.card_le_card hsub
    omega
  -- combine
  have hsum1 : ∑ z' ∈ T, (V.filter (fun I => Y ⊆ I ∧ z' ∈ I)).card = T.card * c := by
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hcN : c ≤ N := by
    apply Finset.card_le_card
    intro I hI
    rw [Finset.mem_filter] at hI ⊢
    exact ⟨hI.1, hI.2.1⟩
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · have : c = 0 := by omega
    rw [this]; simp only [Nat.cast_zero, zero_mul]; positivity
  · -- some valid superset exists, so `k ≤ cnt i`
    obtain ⟨I0, hI0⟩ := Finset.card_pos.mp hNpos
    have hk_le : k + (T ∩ I0).card = cnt i := by rw [add_comm]; exact hTI I0 hI0
    have hsum2 : ∑ I ∈ V.filter (fun I => Y ⊆ I), (T ∩ I).card = N * (cnt i - k) := by
      rw [Finset.sum_congr rfl (fun I hI => show (T ∩ I).card = cnt i - k by
        have := hTI I hI; omega), Finset.sum_const, smul_eq_mul]
    have heq : T.card * c = N * (cnt i - k) := by rw [← hsum1, hdc, hsum2]
    have hR : ((T.card : ℝ) * c) = (N : ℝ) * ((cnt i : ℝ) - k) := by
      have := congrArg (fun t : ℕ => (t : ℝ)) heq
      simp only [Nat.cast_mul] at this
      rw [this, Nat.cast_sub (by omega)]
    have hB : ((Bn bin i).card : ℝ) = T.card + k := by rw [← hTcard]; push_cast; ring
    have hcN' : (c : ℝ) ≤ N := by exact_mod_cast hcN
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [hB]
    nlinarith

/-- negative correlation: a fixed set of points lies in a random valid subset with probability at
most the product of the single-point probabilities -/
lemma neg_corr (K : ℕ) (bin : (Fin n → Bool) → Fin m) (cnt : Fin m → ℕ)
    (Y : Finset (Fin n → Bool)) :
    (((validSubsets K bin cnt).filter (fun I => Y ⊆ I)).card : ℝ) ≤
      ((validSubsets K bin cnt).card : ℝ) *
        ∏ y ∈ Y, ((cnt (bin y) : ℝ) / (Bn bin (bin y)).card) := by
  classical
  induction Y using Finset.induction_on with
  | empty => simp
  | insert z Y hz ih =>
    have hBpos : (0 : ℝ) < (Bn bin (bin z)).card := by
      have : z ∈ Bn bin (bin z) := by simp [Bn]
      exact_mod_cast Finset.card_pos.mpr ⟨z, this⟩
    have h1 : ((validSubsets K bin cnt).filter (fun I => insert z Y ⊆ I)) =
        (validSubsets K bin cnt).filter (fun I => Y ⊆ I ∧ z ∈ I) := by
      ext I
      simp only [Finset.mem_filter, Finset.insert_subset_iff]
      tauto
    rw [h1, Finset.prod_insert hz]
    have hks := key_step K bin cnt Y z hz
    have hc0 : (0 : ℝ) ≤ cnt (bin z) := Nat.cast_nonneg _
    calc (((validSubsets K bin cnt).filter (fun I => Y ⊆ I ∧ z ∈ I)).card : ℝ)
        ≤ (((validSubsets K bin cnt).filter (fun I => Y ⊆ I)).card : ℝ) * cnt (bin z) /
            (Bn bin (bin z)).card := by
          rw [le_div_iff₀ hBpos]; exact hks
      _ ≤ ((validSubsets K bin cnt).card : ℝ) * (∏ y ∈ Y, ((cnt (bin y) : ℝ) / (Bn bin (bin y)).card)) *
            cnt (bin z) / (Bn bin (bin z)).card := by
          apply div_le_div_of_nonneg_right _ hBpos.le
          exact mul_le_mul_of_nonneg_right ih hc0
      _ = _ := by ring

/-- the simulated law: i.i.d. labels from `q`, then uniform within the bin -/
noncomputable def simLaw {S : ℕ} (bin : (Fin n → Bool) → Fin m) (q : Fin m → ℝ)
    (y : Fin S → (Fin n → Bool)) : ℝ :=
  ∏ s, (q (bin (y s)) / (Bn bin (bin (y s))).card)

lemma prod_indicator {S : ℕ} (K : ℕ) (I : Finset (Fin n → Bool)) (y : Fin S → (Fin n → Bool)) :
    ∏ s, (if y s ∈ I then (1 : ℝ) / K else 0) =
      if Finset.univ.image y ⊆ I then ((1 : ℝ) / K) ^ S else 0 := by
  classical
  rw [Finset.prod_ite_zero]
  have hiff : (∀ s ∈ (Finset.univ : Finset (Fin S)), y s ∈ I) ↔ Finset.univ.image y ⊆ I := by
    constructor
    · intro h x hx
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hx
      exact h s (Finset.mem_univ s)
    · intro h s _
      exact h (Finset.mem_image_of_mem y (Finset.mem_univ s))
  by_cases h : Finset.univ.image y ⊆ I
  · rw [if_pos (hiff.mpr h), if_pos h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

/-- for distinct samples the subset law is dominated by the simulated law -/
lemma subset_le_sim {S : ℕ} (K : ℕ) (hK : 0 < K) (bin : (Fin n → Bool) → Fin m)
    (cnt : Fin m → ℕ) (y : Fin S → (Fin n → Bool)) (hy : Function.Injective y) :
    subsetProb K bin cnt y ≤ simLaw bin (fun i => (cnt i : ℝ) / K) y := by
  classical
  unfold subsetProb
  simp only [prod_indicator]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  set V := validSubsets K bin cnt
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hnc := neg_corr K bin cnt (Finset.univ.image y)
  rw [Finset.prod_image (fun a _ b _ h => hy h)] at hnc
  have hsim : simLaw bin (fun i => (cnt i : ℝ) / K) y =
      ((1 : ℝ) / K) ^ S * ∏ s, ((cnt (bin (y s)) : ℝ) / (Bn bin (bin (y s))).card) := by
    unfold simLaw
    have hc : ((1 : ℝ) / K) ^ S = ∏ _s : Fin S, ((1 : ℝ) / K) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hc, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro s _
    ring
  rw [hsim]
  rcases Nat.eq_zero_or_pos V.card with hV0 | hVpos
  · rw [hV0]; simp only [Nat.cast_zero, inv_zero, zero_mul]
    apply mul_nonneg (by positivity)
    exact Finset.prod_nonneg fun s _ => by positivity
  · have hVR : (0 : ℝ) < V.card := by exact_mod_cast hVpos
    rw [inv_mul_le_iff₀ hVR]
    calc ((V.filter (fun I => Finset.univ.image y ⊆ I)).card : ℝ) * ((1 : ℝ) / K) ^ S
        ≤ (V.card : ℝ) * (∏ s, ((cnt (bin (y s)) : ℝ) / (Bn bin (bin (y s))).card)) *
            ((1 : ℝ) / K) ^ S := mul_le_mul_of_nonneg_right hnc (by positivity)
      _ = _ := by ring

/-- pair sums for a product weight -/
lemma pair_sum {S : ℕ} (g : (Fin n → Bool) → ℝ) (hgsum : ∑ x, g x = 1) (s t : Fin S) (hst : s ≠ t) :
    ∑ y : Fin S → (Fin n → Bool), (if y s = y t then ∏ r, g (y r) else 0) = ∑ x, g x * g x := by
  classical
  have hexp : ∀ y : Fin S → (Fin n → Bool), (if y s = y t then ∏ r, g (y r) else 0) =
      ∑ x, ∏ r, (g (y r) * (if r = s then (if y r = x then 1 else 0) else 1) *
        (if r = t then (if y r = x then 1 else 0) else 1)) := by
    intro y
    simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    simp only [mul_assoc]
    rw [← Finset.mul_sum]
    by_cases h : y s = y t
    · rw [if_pos h]
      have : ∑ x, (if y s = x then (1 : ℝ) else 0) * (if y t = x then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single (y s)]
        · simp [h]
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      rw [this, mul_one]
    · rw [if_neg h]
      have : ∑ x, (if y s = x then (1 : ℝ) else 0) * (if y t = x then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        by_cases h1 : y s = x
        · have h2 : y t ≠ x := fun h2 => h (h1.trans h2.symm)
          simp [h1, h2]
        · simp [h1]
      rw [this, mul_zero]
  simp only [hexp]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Fintype.prod_sum (fun (r : Fin S) (v : Fin n → Bool) => g v *
    (if r = s then (if v = x then 1 else 0) else 1) * (if r = t then (if v = x then 1 else 0) else 1))]
  have hr : ∀ r : Fin S, ∑ v, g v * (if r = s then (if v = x then (1 : ℝ) else 0) else 1) *
      (if r = t then (if v = x then 1 else 0) else 1) =
      (if r = s then g x else 1) * (if r = t then g x else 1) := by
    intro r
    by_cases hrs : r = s
    · have hrt : r ≠ t := fun h => hst (hrs.symm.trans h)
      simp only [hrs, if_true, if_neg (hrs ▸ hrt), mul_one]
      rw [Finset.sum_eq_single x]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · by_cases hrt : r = t
      · have hts : t ≠ s := Ne.symm hst
        subst hrt
        simp only [if_neg hts, if_true, mul_one, one_mul]
        rw [Finset.sum_eq_single x]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      · simp only [if_neg hrs, if_neg hrt, mul_one]
        exact hgsum
  simp only [hr, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]

/-- the probability of a repeated sample is at most `S²/(2K)` -/
lemma collision {S : ℕ} (K : ℕ) (hK : 0 < K) (bin : (Fin n → Bool) → Fin m) (cnt : Fin m → ℕ) :
    ∑ y : Fin S → (Fin n → Bool), (if Function.Injective y then 0 else subsetProb K bin cnt y) ≤
      (S : ℝ) ^ 2 / (2 * K) := by
  classical
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  set V := validSubsets K bin cnt with hV
  -- per subset bound
  have hper : ∀ I ∈ V, ∑ y : Fin S → (Fin n → Bool),
      (if Function.Injective y then 0 else ∏ s, (if y s ∈ I then (1 : ℝ) / K else 0)) ≤
        (S : ℝ) ^ 2 / (2 * K) := by
    intro I hI
    have hIcard : I.card = K := by
      simp only [V, validSubsets, Finset.mem_filter] at hI; exact hI.2.1
    set g : (Fin n → Bool) → ℝ := fun x => if x ∈ I then (1 : ℝ) / K else 0 with hg
    have hg0 : ∀ x, 0 ≤ g x := fun x => by simp only [hg]; split_ifs <;> positivity
    have hgsum : ∑ x, g x = 1 := by
      simp only [hg]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hIcard, nsmul_eq_mul]
      field_simp
    have hgsq : ∑ x, g x * g x = 1 / K := by
      have : ∀ x, g x * g x = if x ∈ I then 1 / (K : ℝ) ^ 2 else 0 := by
        intro x
        by_cases hx : x ∈ I
        · simp only [hg, hx, if_true]; ring
        · simp only [hg, hx, if_false]; ring
      simp only [this]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hIcard, nsmul_eq_mul]
      field_simp
    -- union bound over pairs
    set pairs := (Finset.univ : Finset (Fin S × Fin S)).filter (fun st => st.1 < st.2) with hpairs
    have hind : ∀ y : Fin S → (Fin n → Bool),
        (if Function.Injective y then 0 else ∏ s, g (y s)) ≤
          ∑ st ∈ pairs, (if y st.1 = y st.2 then ∏ r, g (y r) else 0) := by
      intro y
      have hprod0 : 0 ≤ ∏ r, g (y r) := Finset.prod_nonneg fun r _ => hg0 _
      split_ifs with hinj
      · exact Finset.sum_nonneg fun st _ => by split_ifs <;> [exact hprod0; exact le_refl 0]
      · -- a collision exists
        rw [Function.Injective] at hinj
        push Not at hinj
        obtain ⟨a, b, hab, hne⟩ := hinj
        rcases lt_or_gt_of_ne hne with h | h
        · have hmem : (a, b) ∈ pairs := by simp [hpairs, h]
          have := Finset.single_le_sum (f := fun st : Fin S × Fin S =>
            (if y st.1 = y st.2 then ∏ r, g (y r) else 0))
            (fun st _ => by split_ifs <;> [exact hprod0; exact le_refl 0]) hmem
          simp only [hab, if_true] at this
          exact this
        · have hmem : (b, a) ∈ pairs := by simp [hpairs, h]
          have := Finset.single_le_sum (f := fun st : Fin S × Fin S =>
            (if y st.1 = y st.2 then ∏ r, g (y r) else 0))
            (fun st _ => by split_ifs <;> [exact hprod0; exact le_refl 0]) hmem
          simp only [hab.symm, if_true] at this
          exact this
    have hpcard : (pairs.card : ℝ) ≤ (S : ℝ) ^ 2 / 2 := by
      have h1 : pairs.card * 2 + S = S * S := by
        have hsplit : (Finset.univ : Finset (Fin S × Fin S)) =
            pairs ∪ ((Finset.univ : Finset (Fin S × Fin S)).filter (fun st => st.2 < st.1)) ∪
              ((Finset.univ : Finset (Fin S × Fin S)).filter (fun st => st.1 = st.2)) := by
          ext st; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, hpairs]
          rcases lt_trichotomy st.1 st.2 with h | h | h <;> simp [h]
        have hsym : ((Finset.univ : Finset (Fin S × Fin S)).filter (fun st => st.2 < st.1)).card =
            pairs.card := by
          apply Finset.card_nbij' (fun st => (st.2, st.1)) (fun st => (st.2, st.1))
          · intro st hst; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hpairs] at hst ⊢; exact hst
          · intro st hst; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hpairs] at hst ⊢; exact hst
          · intro st _; rfl
          · intro st _; rfl
        have hdiag : ((Finset.univ : Finset (Fin S × Fin S)).filter (fun st => st.1 = st.2)).card = S := by
          rw [show ((Finset.univ : Finset (Fin S × Fin S)).filter (fun st => st.1 = st.2)) =
            Finset.univ.image (fun s => (s, s)) by
              ext st; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · intro h; exact ⟨st.1, Prod.ext rfl h⟩
              · rintro ⟨s, rfl⟩; rfl]
          rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_univ,
            Fintype.card_fin]
        have htot : (Finset.univ : Finset (Fin S × Fin S)).card = S * S := by
          simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        rw [hsplit, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, hsym, hdiag] at htot
        · omega
        · rw [Finset.disjoint_left]; intro st h1 h2
          simp only [Finset.mem_filter, hpairs] at h1 h2; exact (lt_asymm h1.2 h2.2).elim
        · rw [Finset.disjoint_left]; intro st h1 h2
          simp only [Finset.mem_union, Finset.mem_filter, hpairs] at h1 h2
          rcases h1 with h1 | h1
          · exact absurd h2.2 (ne_of_lt h1.2)
          · exact absurd h2.2 (ne_of_gt h1.2)
      have h2 : (pairs.card : ℝ) * 2 + S = S * S := by exact_mod_cast h1
      nlinarith [(Nat.cast_nonneg S : (0 : ℝ) ≤ S)]
    calc ∑ y : Fin S → (Fin n → Bool), (if Function.Injective y then 0 else ∏ s, g (y s))
        ≤ ∑ y : Fin S → (Fin n → Bool), ∑ st ∈ pairs, (if y st.1 = y st.2 then ∏ r, g (y r) else 0) :=
          Finset.sum_le_sum fun y _ => hind y
      _ = ∑ st ∈ pairs, ∑ y : Fin S → (Fin n → Bool), (if y st.1 = y st.2 then ∏ r, g (y r) else 0) :=
          Finset.sum_comm
      _ = ∑ st ∈ pairs, (1 / (K : ℝ)) := by
          apply Finset.sum_congr rfl
          intro st hst
          simp only [hpairs, Finset.mem_filter] at hst
          rw [pair_sum g hgsum st.1 st.2 (ne_of_lt hst.2), hgsq]
      _ = pairs.card / K := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (S : ℝ) ^ 2 / 2 / K := div_le_div_of_nonneg_right hpcard hKpos.le
      _ = (S : ℝ) ^ 2 / (2 * K) := by ring
  -- average over subsets
  unfold subsetProb
  simp only [← hV]
  have hsplit : ∀ y : Fin S → (Fin n → Bool), (if Function.Injective y then 0 else
      ((V.card : ℝ))⁻¹ * ∑ I ∈ V, ∏ s, (if y s ∈ I then (1 : ℝ) / K else 0)) =
      ((V.card : ℝ))⁻¹ * ∑ I ∈ V, (if Function.Injective y then 0 else
        ∏ s, (if y s ∈ I then (1 : ℝ) / K else 0)) := by
    intro y; split_ifs <;> simp
  simp only [hsplit]
  rw [← Finset.mul_sum, Finset.sum_comm]
  rcases Nat.eq_zero_or_pos V.card with hV0 | hVpos
  · rw [hV0]; simp only [Nat.cast_zero, inv_zero, zero_mul]; positivity
  · have hVR : (0 : ℝ) < V.card := by exact_mod_cast hVpos
    rw [inv_mul_le_iff₀ hVR]
    calc ∑ I ∈ V, ∑ y : Fin S → (Fin n → Bool),
          (if Function.Injective y then 0 else ∏ s, (if y s ∈ I then (1 : ℝ) / K else 0))
        ≤ ∑ _I ∈ V, (S : ℝ) ^ 2 / (2 * K) := Finset.sum_le_sum hper
      _ = V.card * ((S : ℝ) ^ 2 / (2 * K)) := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ### Rounding -/

/-- partial sums along `ℕ` -/
noncomputable def psum {m : ℕ} (p : Fin m → ℝ) (j : ℕ) : ℝ :=
  ∑ l ∈ Finset.univ.filter (fun l : Fin m => (l : ℕ) < j), p l

lemma roundCount_eq {m : ℕ} (K : ℕ) (p : Fin m → ℝ) (i : Fin m) :
    roundCount K p i = ⌊(K : ℝ) * psum p (i + 1) + 1 / 2⌋ - ⌊(K : ℝ) * psum p i + 1 / 2⌋ := by
  have h1 : Finset.univ.filter (fun j : Fin m => j ≤ i) =
      Finset.univ.filter (fun l : Fin m => (l : ℕ) < i + 1) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Fin.le_iff_val_le_val]
    omega
  have h2 : Finset.univ.filter (fun j : Fin m => j < i) =
      Finset.univ.filter (fun l : Fin m => (l : ℕ) < i) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Fin.lt_iff_val_lt_val]
  unfold roundCount psum
  rw [h1, h2]

lemma psum_mono {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) {a b : ℕ} (hab : a ≤ b) :
    psum p a ≤ psum p b := by
  unfold psum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    omega
  · intro l _ _; exact hp l

lemma psum_zero {m : ℕ} (p : Fin m → ℝ) : psum p 0 = 0 := by simp [psum]

lemma psum_top {m : ℕ} (p : Fin m → ℝ) : psum p m = ∑ i, p i := by
  unfold psum
  congr 1
  ext l; simp [l.2]

lemma roundCount_nonneg {m : ℕ} (K : ℕ) (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (i : Fin m) :
    0 ≤ roundCount K p i := by
  rw [roundCount_eq]
  have h := psum_mono p hp (Nat.le_succ (i : ℕ))
  have : (K : ℝ) * psum p i + 1 / 2 ≤ (K : ℝ) * psum p (i + 1) + 1 / 2 := by
    have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg K)
    linarith
  have := Int.floor_mono this
  omega

lemma roundCount_sum {m : ℕ} (K : ℕ) (p : Fin m → ℝ) (hsum : ∑ i, p i = 1) :
    ∑ i, roundCount K p i = K := by
  simp only [roundCount_eq]
  have := Finset.sum_range_sub (fun j => ⌊(K : ℝ) * psum p j + 1 / 2⌋) m
  rw [← Fin.sum_univ_eq_sum_range] at this
  rw [this, psum_top, hsum, psum_zero, mul_one, mul_zero, zero_add]
  have h1 : ⌊(K : ℝ) + 1 / 2⌋ = K := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  have h2 : ⌊(1 / 2 : ℝ)⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
  rw [h1, h2, sub_zero]

lemma roundCount_close {m : ℕ} (K : ℕ) (p : Fin m → ℝ) (i : Fin m) :
    |(roundCount K p i : ℝ) - K * p i| ≤ 1 := by
  rw [roundCount_eq]
  set x := (K : ℝ) * psum p (i + 1) + 1 / 2
  set y := (K : ℝ) * psum p i + 1 / 2
  have hpd : psum p (i + 1) - psum p i = p i := by
    simp only [psum]
    rw [← Finset.sum_sdiff (show Finset.univ.filter (fun l : Fin m => (l : ℕ) < i) ⊆
      Finset.univ.filter (fun l : Fin m => (l : ℕ) < i + 1) by
        intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢; omega)]
    have : Finset.univ.filter (fun l : Fin m => (l : ℕ) < i + 1) \
        Finset.univ.filter (fun l : Fin m => (l : ℕ) < i) = {i} := by
      ext l
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, not_lt]
      constructor
      · rintro ⟨h1, h2⟩; exact Fin.ext (by omega)
      · rintro rfl; omega
    rw [this, Finset.sum_singleton]
    ring
  have hxy : x - y = K * p i := by
    simp only [x, y]
    rw [← hpd]
    ring
  have hx1 := Int.floor_le x
  have hx2 := Int.lt_floor_add_one x
  have hy1 := Int.floor_le y
  have hy2 := Int.lt_floor_add_one y
  rw [abs_le]
  push_cast
  constructor <;> linarith

lemma roundDist_simplex {m : ℕ} (K : ℕ) (hK : 0 < K) (p : Fin m → ℝ)
    (hp : p ∈ stdSimplex ℝ (Fin m)) : roundDist K p ∈ stdSimplex ℝ (Fin m) := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨fun i => ?_, ?_⟩
  · unfold roundDist
    apply div_nonneg _ hKR.le
    exact_mod_cast roundCount_nonneg K p hp.1 i
  · unfold roundDist
    rw [← Finset.sum_div]
    have := roundCount_sum K p hp.2
    have h : (∑ i, (roundCount K p i : ℝ)) = K := by exact_mod_cast this
    rw [h, div_self hKR.ne']

lemma roundDist_close {m : ℕ} (K : ℕ) (hK : 0 < K) (p : Fin m → ℝ) :
    ∑ i, |roundDist K p i - p i| ≤ m / K := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have h : ∀ i, |roundDist K p i - p i| ≤ 1 / K := by
    intro i
    unfold roundDist
    have := roundCount_close K p i
    rw [show (roundCount K p i : ℝ) / K - p i = ((roundCount K p i : ℝ) - K * p i) / K by
      field_simp]
    rw [abs_div, abs_of_pos hKR]
    exact div_le_div_of_nonneg_right this hKR.le
  calc ∑ i, |roundDist K p i - p i| ≤ ∑ _i : Fin m, 1 / (K : ℝ) := Finset.sum_le_sum fun i _ => h i
    _ = m / K := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ### Product laws -/

lemma sum_cons {X : Type*} [Fintype X] {S : ℕ} {M : Type*} [AddCommMonoid M]
    (F : (Fin (S + 1) → X) → M) :
    ∑ x, F x = ∑ a, ∑ x' : Fin S → X, F (Fin.cons a x') := by
  rw [← (Fin.consEquiv (fun _ : Fin (S + 1) => X)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma iid_tv {m : ℕ} (p q : Fin m → ℝ) (hp : p ∈ stdSimplex ℝ (Fin m))
    (hq : q ∈ stdSimplex ℝ (Fin m)) :
    ∀ S : ℕ, ∑ x : Fin S → Fin m, |(∏ s, p (x s)) - ∏ s, q (x s)| ≤ S * ∑ i, |p i - q i| := by
  intro S
  induction S with
  | zero => simp
  | succ S ih =>
    rw [sum_cons]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hsp : ∀ S' : ℕ, ∑ x : Fin S' → Fin m, ∏ s, p (x s) = 1 := by
      intro S'
      rw [← Fintype.prod_sum (fun (_ : Fin S') (i : Fin m) => p i)]
      simp [hp.2]
    have hpt : ∀ (a : Fin m) (x' : Fin S → Fin m),
        |p a * ∏ s, p (x' s) - q a * ∏ s, q (x' s)| ≤
          |p a - q a| * ∏ s, p (x' s) + q a * |(∏ s, p (x' s)) - ∏ s, q (x' s)| := by
      intro a x'
      have h1 : p a * ∏ s, p (x' s) - q a * ∏ s, q (x' s) =
          (p a - q a) * ∏ s, p (x' s) + q a * ((∏ s, p (x' s)) - ∏ s, q (x' s)) := by ring
      rw [h1]
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun s _ => hp.1 _),
        abs_of_nonneg (hq.1 a)]
    calc ∑ a, ∑ x' : Fin S → Fin m, |p a * ∏ s, p (x' s) - q a * ∏ s, q (x' s)|
        ≤ ∑ a, ∑ x' : Fin S → Fin m,
            (|p a - q a| * ∏ s, p (x' s) + q a * |(∏ s, p (x' s)) - ∏ s, q (x' s)|) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x' _ => hpt a x'
      _ = ∑ a, (|p a - q a| * 1 + q a * ∑ x' : Fin S → Fin m, |(∏ s, p (x' s)) - ∏ s, q (x' s)|) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsp]
      _ ≤ ∑ a, (|p a - q a| * 1 + q a * (S * ∑ i, |p i - q i|)) := by
          apply Finset.sum_le_sum
          intro a _
          have := mul_le_mul_of_nonneg_left ih (hq.1 a)
          linarith
      _ = ((S + 1 : ℕ) : ℝ) * ∑ i, |p i - q i| := by
          have e : ∑ a, (|p a - q a| * 1 + q a * (S * ∑ i, |p i - q i|)) =
              (∑ i, |p i - q i|) + (∑ a, q a) * (S * ∑ i, |p i - q i|) := by
            rw [Finset.sum_add_distrib, Finset.sum_mul]
            simp only [mul_one]
          rw [e, hq.2]
          push_cast
          ring

lemma bins_nonempty {n m : ℕ} (bin : (Fin n → Bool) → Fin m) (hbin : IsBalancedBins bin)
    (hnm : m ≤ 2 ^ n) (i : Fin m) : 0 < (Bn bin i).card := by
  by_contra h
  push Not at h
  have h0 : (Bn bin i).card = 0 := by omega
  have hle : ∀ j, (Bn bin j).card ≤ 1 := by
    intro j
    have := hbin j i
    simp only [Bn] at h0
    have h0' : ((Finset.univ.filter fun b => bin b = i).card : ℤ) = 0 := by exact_mod_cast h0
    have : ((Finset.univ.filter fun b => bin b = j).card : ℤ) ≤ 1 := by linarith
    unfold Bn; exact_mod_cast this
  have htot : ∑ j, (Bn bin j).card = 2 ^ n := by
    unfold Bn
    rw [← Finset.card_eq_sum_card_fiberwise (fun b _ => Finset.mem_univ (bin b)), Finset.card_univ]
    simp
  have hsum : ∑ j, (Bn bin j).card ≤ m - 1 := by
    calc ∑ j, (Bn bin j).card = ∑ j ∈ Finset.univ.erase i, (Bn bin j).card := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), h0, add_zero]
      _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum fun j _ => hle j
      _ = m - 1 := by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact i.elim0)
  omega

lemma sim_sum_one {n m S : ℕ} (bin : (Fin n → Bool) → Fin m) (hne : ∀ i, 0 < (Bn bin i).card)
    (p : Fin m → ℝ) (hp : ∑ i, p i = 1) :
    ∑ y : Fin S → (Fin n → Bool), simLaw bin p y = 1 := by
  unfold simLaw
  rw [← Fintype.prod_sum (fun (_ : Fin S) (v : Fin n → Bool) => p (bin v) / (Bn bin (bin v)).card)]
  have h1 : ∑ v : Fin n → Bool, p (bin v) / (Bn bin (bin v)).card = 1 := by
    rw [← Finset.sum_fiberwise Finset.univ bin]
    rw [← hp]
    apply Finset.sum_congr rfl
    intro i _
    have : ∀ v ∈ Finset.univ.filter (fun v => bin v = i),
        p (bin v) / (Bn bin (bin v)).card = p i / (Bn bin i).card := by
      intro v hv
      rw [Finset.mem_filter] at hv
      rw [hv.2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.univ.filter (fun v => bin v = i)).card : ℝ) = (Bn bin i).card := rfl
    rw [hc]
    have hpos : (0 : ℝ) < (Bn bin i).card := by exact_mod_cast hne i
    field_simp
  simp [h1]

lemma sim_tv {n m S : ℕ} (bin : (Fin n → Bool) → Fin m) (hne : ∀ i, 0 < (Bn bin i).card)
    (p q : Fin m → ℝ) :
    ∑ y : Fin S → (Fin n → Bool), |simLaw bin q y - simLaw bin p y| =
      ∑ x : Fin S → Fin m, |(∏ s, q (x s)) - ∏ s, p (x s)| := by
  classical
  have hpt : ∀ y : Fin S → (Fin n → Bool), |simLaw bin q y - simLaw bin p y| =
      ∑ x : Fin S → Fin m, |(∏ s, q (x s)) - ∏ s, p (x s)| *
        ∏ s, (if bin (y s) = x s then (1 : ℝ) / (Bn bin (x s)).card else 0) := by
    intro y
    rw [Finset.sum_eq_single (fun s => bin (y s))]
    · simp only [if_true]
      unfold simLaw
      have e1 : ∀ r : Fin m → ℝ, ∏ s, (r (bin (y s)) / (Bn bin (bin (y s))).card) =
          (∏ s, r (bin (y s))) * ∏ s, ((1 : ℝ) / (Bn bin (bin (y s))).card) := by
        intro r; rw [← Finset.prod_mul_distrib]; apply Finset.prod_congr rfl; intro s _; ring
      rw [e1 q, e1 p, ← sub_mul, abs_mul,
        abs_of_nonneg (show (0 : ℝ) ≤ ∏ s, ((1 : ℝ) / (Bn bin (bin (y s))).card) from
          Finset.prod_nonneg fun s _ => by positivity)]
    · intro x _ hx
      have : ∃ s, bin (y s) ≠ x s := by
        by_contra h
        push Not at h
        exact hx (funext fun s => (h s).symm)
      obtain ⟨s, hs⟩ := this
      rw [Finset.prod_eq_zero (f := fun s => if bin (y s) = x s then (1 : ℝ) / (Bn bin (x s)).card
        else 0) (Finset.mem_univ s) (if_neg hs), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [hpt]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun (s : Fin S) (v : Fin n → Bool) =>
    if bin v = x s then (1 : ℝ) / (Bn bin (x s)).card else 0)]
  have h1 : ∀ s : Fin S, ∑ v : Fin n → Bool, (if bin v = x s then (1 : ℝ) / (Bn bin (x s)).card else 0) = 1 := by
    intro s
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.univ.filter (fun v => bin v = x s)).card : ℝ) = (Bn bin (x s)).card := rfl
    rw [hc]
    have hpos : (0 : ℝ) < (Bn bin (x s)).card := by exact_mod_cast hne (x s)
    field_simp
  simp only [h1, Finset.prod_const_one, mul_one]

/-! ### The simulation -/

/-- the simulation kernel: uniform within the bin of each label -/
noncomputable def wk {n m S : ℕ} (bin : (Fin n → Bool) → Fin m) (x : Fin S → Fin m)
    (y : Fin S → (Fin n → Bool)) : ℝ :=
  ∏ s, (if bin (y s) = x s then (1 : ℝ) / (Bn bin (x s)).card else 0)

lemma wk_nonneg {n m S : ℕ} (bin : (Fin n → Bool) → Fin m) (x : Fin S → Fin m)
    (y : Fin S → (Fin n → Bool)) : 0 ≤ wk bin x y :=
  Finset.prod_nonneg fun s _ => by split_ifs <;> positivity

lemma wk_sum {n m S : ℕ} (bin : (Fin n → Bool) → Fin m) (hne : ∀ i, 0 < (Bn bin i).card)
    (x : Fin S → Fin m) : ∑ y, wk bin x y = 1 := by
  unfold wk
  rw [← Fintype.prod_sum (fun (s : Fin S) (v : Fin n → Bool) =>
    if bin v = x s then (1 : ℝ) / (Bn bin (x s)).card else 0)]
  have h1 : ∀ s : Fin S, ∑ v : Fin n → Bool,
      (if bin v = x s then (1 : ℝ) / (Bn bin (x s)).card else 0) = 1 := by
    intro s
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.univ.filter (fun v => bin v = x s)).card : ℝ) = (Bn bin (x s)).card := rfl
    rw [hc]
    have hpos : (0 : ℝ) < (Bn bin (x s)).card := by exact_mod_cast hne (x s)
    field_simp
  simp only [h1, Finset.prod_const_one]

lemma iid_wk {n m S : ℕ} (bin : (Fin n → Bool) → Fin m) (p : Fin m → ℝ)
    (y : Fin S → (Fin n → Bool)) :
    ∑ x : Fin S → Fin m, iidProb p x * wk bin x y = simLaw bin p y := by
  classical
  rw [Finset.sum_eq_single (fun s => bin (y s))]
  · unfold iidProb wk simLaw
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro s _
    simp only [if_true]
    ring
  · intro x _ hx
    have : ∃ s, bin (y s) ≠ x s := by
      by_contra h
      push Not at h
      exact hx (funext fun s => (h s).symm)
    obtain ⟨s, hs⟩ := this
    unfold wk
    rw [Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

open MeasureTheory in
/-- the simulating algorithm -/
noncomputable def simAlg {n m S : ℕ} {V : Type*} [MeasurableSpace V] (bin : (Fin n → Bool) → Fin m)
    (alg' : (Fin S → (Fin n → Bool)) → Measure V) (x : Fin S → Fin m) : Measure V :=
  ∑ y, ENNReal.ofReal (wk bin x y) • alg' y

open MeasureTheory in
lemma simAlg_apply {n m S : ℕ} {V : Type*} [MeasurableSpace V] (bin : (Fin n → Bool) → Fin m)
    (alg' : (Fin S → (Fin n → Bool)) → Measure V) (halg' : ∀ y, IsProbabilityMeasure (alg' y))
    (x : Fin S → Fin m) (G : Set V) :
    (simAlg bin alg' x G).toReal = ∑ y, wk bin x y * (alg' y G).toReal := by
  unfold simAlg
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro y _
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (wk_nonneg bin x y)]
  · intro y _
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

open MeasureTheory in
lemma simAlg_prob {n m S : ℕ} {V : Type*} [MeasurableSpace V] (bin : (Fin n → Bool) → Fin m)
    (hne : ∀ i, 0 < (Bn bin i).card)
    (alg' : (Fin S → (Fin n → Bool)) → Measure V) (halg' : ∀ y, IsProbabilityMeasure (alg' y))
    (x : Fin S → Fin m) : IsProbabilityMeasure (simAlg bin alg' x) := by
  constructor
  unfold simAlg
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => wk_nonneg bin x y), wk_sum bin hne x,
    ENNReal.ofReal_one]

end L6T


open L6T MeasureTheory in
theorem solution {m : ℕ} {V : Type*} [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    (f : (Fin m → ℝ) → V) (L ε δ : ℝ) (P : Set (Fin m → ℝ)) (S K n : ℕ)
    (bin : (Fin n → Bool) → Fin m)
    (hε : 0 < ε) (hδ : 0 < δ) (hP : P ⊆ stdSimplex ℝ (Fin m))
    (hLip : ∀ p ∈ stdSimplex ℝ (Fin m), ∀ q ∈ stdSimplex ℝ (Fin m),
      dist (f p) (f q) ≤ L * tvDist p q)
    (hLB : ∀ alg : (Fin S → Fin m) → Measure V, (∀ x, IsProbabilityMeasure (alg x)) →
      ∃ p ∈ P, algSuccess (iidProb p) alg (Metric.closedBall (f p) (2 * ε)) < 1 - 3 * δ)
    (hK1 : L * m / (2 * ε) ≤ K) (hK2 : (S : ℝ) * m / (2 * δ) ≤ K)
    (hK3 : (S : ℝ) ^ 2 / (2 * δ) ≤ K)
    (hn : Real.logb 2 ((m : ℝ) * K) ≤ n) (hbin : IsBalancedBins bin) :
    ∀ alg : (Fin S → (Fin n → Bool)) → Measure V, (∀ y, IsProbabilityMeasure (alg y)) →
      ∃ p ∈ P, algSuccess (subsetProb K bin fun i => (roundCount K p i).toNat) alg
        (Metric.closedBall (f (roundDist K p)) ε) < 1 - δ := by
  intro alg' halg'
  by_contra hcon
  push Not at hcon
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · -- degenerate case `K = 0`: then `S = 0`, and `f` is constant on the simplex
    exfalso
    have hS0 : S = 0 := by
      have h1 : (S : ℝ) ^ 2 / (2 * δ) ≤ 0 := by rw [hK0] at hK3; simpa using hK3
      have h2 : (S : ℝ) ^ 2 ≤ 0 := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp h1
        linarith
      have : (S : ℝ) = 0 := by nlinarith [sq_nonneg (S : ℝ)]
      exact_mod_cast this
    subst hS0
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · subst hm0
      obtain ⟨p, hpP, -⟩ := hLB (fun _ => alg' (fun s => s.elim0)) (fun _ => halg' _)
      have := (hP hpP).2
      simp at this
    · have hL : L ≤ 0 := by
        have h1 : L * m / (2 * ε) ≤ 0 := by rw [hK0] at hK1; simpa using hK1
        have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp h1
        have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
        nlinarith
      set e0 : Fin m → ℝ := Pi.single ⟨0, hmpos⟩ 1 with he0
      have he0s : e0 ∈ stdSimplex ℝ (Fin m) := by
        refine ⟨fun i => ?_, ?_⟩
        · simp only [he0, Pi.single_apply]; split_ifs <;> norm_num
        · simp [he0]
      obtain ⟨p, hpP, hfail⟩ := hLB (fun _ => Measure.dirac (f e0)) (fun _ => inferInstance)
      have hfp : f p = f e0 := by
        have h1 := hLip p (hP hpP) e0 he0s
        have h2 : 0 ≤ tvDist p e0 := by unfold tvDist; positivity
        have h3 : dist (f p) (f e0) ≤ 0 := le_trans h1 (mul_nonpos_of_nonpos_of_nonneg hL h2)
        exact dist_le_zero.mp h3
      have hmem : f e0 ∈ Metric.closedBall (f p) (2 * ε) := by
        rw [Metric.mem_closedBall, hfp, dist_self]; positivity
      have hval : algSuccess (iidProb p) (fun _ : Fin 0 → Fin m => Measure.dirac (f e0))
          (Metric.closedBall (f p) (2 * ε)) = 1 := by
        unfold algSuccess iidProb
        rw [Fintype.sum_unique]
        simp [Measure.dirac_apply_of_mem hmem]
      linarith
  · -- main case
    have hKR : (0 : ℝ) < K := by exact_mod_cast hKpos
    have hm2n : m ≤ 2 ^ n := by
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · rw [hm0]; exact Nat.zero_le _
      · have hpos : (0 : ℝ) < (m : ℝ) * K := by positivity
        have h1 : (m : ℝ) * K ≤ 2 ^ (n : ℝ) :=
          (Real.logb_le_iff_le_rpow (by norm_num) hpos).mp hn
        rw [Real.rpow_natCast] at h1
        have h2 : (m : ℝ) ≤ (m : ℝ) * K := by
          have : (1 : ℝ) ≤ K := by exact_mod_cast hKpos
          nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
        exact_mod_cast le_trans h2 h1
    have hne : ∀ i, 0 < (Bn bin i).card := bins_nonempty bin hbin hm2n
    obtain ⟨p, hpP, hfail⟩ := hLB (simAlg bin alg') (simAlg_prob bin hne alg' halg')
    have hp : p ∈ stdSimplex ℝ (Fin m) := hP hpP
    set q := roundDist K p with hqdef
    have hq : q ∈ stdSimplex ℝ (Fin m) := roundDist_simplex K hKpos p hp
    set cnt : Fin m → ℕ := fun i => (roundCount K p i).toNat with hcnt
    have hcntq : (fun i => (cnt i : ℝ) / K) = q := by
      funext i
      simp only [hcnt, hqdef, roundDist]
      rw [show ((roundCount K p i).toNat : ℝ) = (roundCount K p i : ℝ) by
        exact_mod_cast Int.toNat_of_nonneg (roundCount_nonneg K p hp.1 i)]
    -- the success sets
    set G1 := Metric.closedBall (f q) ε with hG1
    set G2 := Metric.closedBall (f p) (2 * ε) with hG2
    have hball : G1 ⊆ G2 := by
      intro v hv
      rw [hG1, Metric.mem_closedBall] at hv
      rw [hG2, Metric.mem_closedBall]
      have hd : dist (f q) (f p) ≤ ε := by
        have h1 := hLip q hq p hp
        have htv : tvDist q p ≤ m / (2 * K) := by
          unfold tvDist
          have h0 := roundDist_close K hKpos p
          have h2 : (∑ i, |q i - p i|) * K ≤ m := by
            have := mul_le_mul_of_nonneg_right h0 hKR.le
            rwa [div_mul_cancel₀ _ hKR.ne'] at this
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          linarith
        have htv0 : 0 ≤ tvDist q p := by unfold tvDist; positivity
        rcases le_or_gt 0 L with hL | hL
        · have h2 : L * tvDist q p ≤ L * (m / (2 * K)) := mul_le_mul_of_nonneg_left htv hL
          have h3 : L * (m / (2 * K)) ≤ ε := by
            rw [show L * (m / (2 * K)) = L * m / (2 * ε) * ε / K by field_simp]
            rw [div_le_iff₀ hKR]
            have := mul_le_mul_of_nonneg_right hK1 hε.le
            linarith
          linarith
        · have : L * tvDist q p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hL.le htv0
          linarith
      calc dist v (f p) ≤ dist v (f q) + dist (f q) (f p) := dist_triangle _ _ _
        _ ≤ ε + ε := add_le_add hv hd
        _ = 2 * ε := by ring
    -- the success values
    set a : (Fin S → (Fin n → Bool)) → ℝ := fun y => (alg' y G1).toReal with ha
    have ha0 : ∀ y, 0 ≤ a y := fun y => ENNReal.toReal_nonneg
    have ha1 : ∀ y, a y ≤ 1 := by
      intro y
      simp only [ha]
      have : alg' y G1 ≤ 1 := prob_le_one
      have h := ENNReal.toReal_mono ENNReal.one_ne_top this
      simpa using h
    have hsucc1 : algSuccess (iidProb p) (simAlg bin alg') G1 =
        ∑ y : Fin S → (Fin n → Bool), simLaw bin p y * a y := by
      unfold algSuccess
      simp only [simAlg_apply bin alg' halg', Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [← iid_wk bin p y, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      ring
    have hmono : algSuccess (iidProb p) (simAlg bin alg') G1 ≤
        algSuccess (iidProb p) (simAlg bin alg') G2 := by
      unfold algSuccess
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun s _ => hp.1 _)
      have := simAlg_prob bin hne alg' halg' x
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hball)
    have hsub := hcon p hpP
    have hsub' : algSuccess (subsetProb K bin cnt) alg' G1 =
        ∑ y : Fin S → (Fin n → Bool), subsetProb K bin cnt y * a y := rfl
    -- the subset law is close to the simulated law
    have hsub0 : ∀ y : Fin S → (Fin n → Bool), 0 ≤ subsetProb K bin cnt y := by
      intro y; unfold subsetProb
      apply mul_nonneg (by positivity)
      exact Finset.sum_nonneg fun I _ => Finset.prod_nonneg fun s _ => by split_ifs <;> positivity
    have hsimq0 : ∀ y : Fin S → (Fin n → Bool), 0 ≤ simLaw bin q y := fun y =>
      Finset.prod_nonneg fun s _ => div_nonneg (hq.1 _) (Nat.cast_nonneg _)
    have hpart1 : ∑ y : Fin S → (Fin n → Bool), max (subsetProb K bin cnt y - simLaw bin q y) 0 ≤ δ := by
      have hpt : ∀ y : Fin S → (Fin n → Bool), max (subsetProb K bin cnt y - simLaw bin q y) 0 ≤
          if Function.Injective y then 0 else subsetProb K bin cnt y := by
        intro y
        split_ifs with hy
        · have := subset_le_sim K hKpos bin cnt y hy
          rw [hcntq] at this
          simp only [max_le_iff, le_refl, and_true]
          linarith
        · simp only [max_le_iff]
          exact ⟨by linarith [hsimq0 y], hsub0 y⟩
      calc ∑ y : Fin S → (Fin n → Bool), max (subsetProb K bin cnt y - simLaw bin q y) 0
          ≤ ∑ y : Fin S → (Fin n → Bool), (if Function.Injective y then 0 else subsetProb K bin cnt y) :=
            Finset.sum_le_sum fun y _ => hpt y
        _ ≤ (S : ℝ) ^ 2 / (2 * K) := collision K hKpos bin cnt
        _ ≤ δ := by
            rw [div_le_iff₀ (by positivity)]
            have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp hK3
            linarith
    have hpart2 : ∑ y : Fin S → (Fin n → Bool), max (simLaw bin q y - simLaw bin p y) 0 ≤ δ := by
      have hpt : ∀ y : Fin S → (Fin n → Bool), max (simLaw bin q y - simLaw bin p y) 0 =
          (|simLaw bin q y - simLaw bin p y| + (simLaw bin q y - simLaw bin p y)) / 2 := by
        intro y
        rcases le_or_gt 0 (simLaw bin q y - simLaw bin p y) with h | h
        · rw [max_eq_left h, abs_of_nonneg h]; ring
        · rw [max_eq_right h.le, abs_of_neg h]; ring
      simp only [hpt]
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        sim_sum_one bin hne q hq.2, sim_sum_one bin hne p hp.2, sub_self, add_zero,
        sim_tv bin hne p q]
      have h1 := iid_tv q p hq hp S
      have h2 : ∑ i, |q i - p i| ≤ m / K := roundDist_close K hKpos p
      have h3 : (S : ℝ) * ∑ i, |q i - p i| ≤ S * (m / K) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg S)
      have h4 : (S : ℝ) * (m / K) ≤ 2 * δ := by
        rw [show (S : ℝ) * (m / K) = S * m / K by ring, div_le_iff₀ hKR]
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp hK2
        linarith
      linarith
    have hgap : ∑ y : Fin S → (Fin n → Bool), subsetProb K bin cnt y * a y -
        ∑ y : Fin S → (Fin n → Bool), simLaw bin p y * a y ≤ 2 * δ := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ y : Fin S → (Fin n → Bool), (subsetProb K bin cnt y * a y - simLaw bin p y * a y)
          ≤ ∑ y : Fin S → (Fin n → Bool), (max (subsetProb K bin cnt y - simLaw bin q y) 0 +
              max (simLaw bin q y - simLaw bin p y) 0) := by
            apply Finset.sum_le_sum
            intro y _
            have e : subsetProb K bin cnt y * a y - simLaw bin p y * a y =
                (subsetProb K bin cnt y - simLaw bin p y) * a y := by ring
            rw [e]
            have h1 : (subsetProb K bin cnt y - simLaw bin p y) * a y ≤
                max (subsetProb K bin cnt y - simLaw bin p y) 0 := by
              rcases le_or_gt 0 (subsetProb K bin cnt y - simLaw bin p y) with h | h
              · rw [max_eq_left h]
                calc (subsetProb K bin cnt y - simLaw bin p y) * a y
                    ≤ (subsetProb K bin cnt y - simLaw bin p y) * 1 :=
                      mul_le_mul_of_nonneg_left (ha1 y) h
                  _ = _ := mul_one _
              · rw [max_eq_right h.le]
                exact mul_nonpos_of_nonpos_of_nonneg h.le (ha0 y)
            have h2 : max (subsetProb K bin cnt y - simLaw bin p y) 0 ≤
                max (subsetProb K bin cnt y - simLaw bin q y) 0 +
                  max (simLaw bin q y - simLaw bin p y) 0 := by
              rw [max_le_iff]
              constructor
              · have := le_max_left (subsetProb K bin cnt y - simLaw bin q y) 0
                have := le_max_left (simLaw bin q y - simLaw bin p y) 0
                linarith
              · positivity
            linarith
        _ = ∑ y : Fin S → (Fin n → Bool), max (subsetProb K bin cnt y - simLaw bin q y) 0 +
              ∑ y : Fin S → (Fin n → Bool), max (simLaw bin q y - simLaw bin p y) 0 :=
            Finset.sum_add_distrib
        _ ≤ δ + δ := add_le_add hpart1 hpart2
        _ = 2 * δ := by ring
    rw [hsub'] at hsub
    rw [hsucc1] at hmono
    linarith
