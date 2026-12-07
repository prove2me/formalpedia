-- Prove2me | solution 1 for EditPRC.Boost.proposition_3_14
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:25:41.283197+00:00
-- url     : https://prove2.me/submissions/84ccd4b5-809b-4515-85e0-023498419f2c

import Mathlib
import Definitions.hex_c2.hex_4a.Def_EditPRC_Boost_Machine
import Definitions.hex_de.hex_c5.Def_EditPRC_Boost_SelfMatching

open EditPRC.Boost

namespace EditPRCProp314

lemma card_strictMono_le (T n : ℕ) :
    (Finset.univ.filter (fun f : Fin T → Fin n => StrictMono f)).card ≤ n.choose T := by
  classical
  calc _ ≤ (Finset.powersetCard T (Finset.univ : Finset (Fin n))).card := by
        apply Finset.card_le_card_of_injOn (fun f => Finset.univ.image f)
        · intro f hf
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf
          simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          rw [Finset.card_image_of_injective _ hf.injective]; simp
        · intro f hf g hg hfg
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf hg
          have h := congrArg (fun s : Finset (Fin n) => (s : Set (Fin n))) hfg
          simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at h
          exact (hf.range_inj hg).1 h
    _ = n.choose T := by simp

open Classical in
lemma card_pair_le {Γ : Type} [Fintype Γ] {n T : ℕ} (i j : Fin T → Fin n)
    (hi : StrictMono i) (hj : StrictMono j) :
    (Finset.univ.filter (fun s : Fin n → Γ =>
      (∀ l, i l ≠ j l) ∧ ∀ l, s (i l) = s (j l))).card ≤ Fintype.card Γ ^ (n - T) := by
  classical
  by_cases hne : ∀ l, i l ≠ j l
  swap
  · simp [hne]
  set m : Fin T → Fin n := fun l => max (i l) (j l) with hm
  have hmono : StrictMono m := fun a b h =>
    max_lt (lt_max_of_lt_left (hi h)) (lt_max_of_lt_right (hj h))
  set M : Finset (Fin n) := Finset.univ.image m
  have hMcard : M.card = T := by
    rw [Finset.card_image_of_injective _ hmono.injective]; simp
  have hcompl : (Mᶜ).card = n - T := by
    rw [Finset.card_compl, hMcard, Fintype.card_fin]
  -- each constrained value equals an earlier one
  have hstep : ∀ s : Fin n → Γ, (∀ l, s (i l) = s (j l)) →
      ∀ l, min (i l) (j l) < m l ∧ s (m l) = s (min (i l) (j l)) := by
    intro s hs l
    rcases lt_or_gt_of_ne (hne l) with h | h
    · simp only [hm, max_eq_right h.le, min_eq_left h.le]; exact ⟨h, (hs l).symm⟩
    · simp only [hm, max_eq_left h.le, min_eq_right h.le]; exact ⟨h, hs l⟩
  calc _ ≤ (Finset.univ : Finset ({x // x ∈ Mᶜ} → Γ)).card := by
        apply Finset.card_le_card_of_injOn (fun s x => s x.1)
        · intro s _; simp
        · intro s hs s' hs' hss'
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs hs'
          funext p
          induction p using WellFoundedLT.induction with
          | _ p ih =>
            by_cases hp : p ∈ Mᶜ
            · exact congrFun hss' ⟨p, hp⟩
            · rw [Finset.mem_compl, not_not] at hp
              obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hp
              obtain ⟨hlt, h1⟩ := hstep s hs.2 l
              obtain ⟨-, h2⟩ := hstep s' hs'.2 l
              rw [h1, h2, ih _ hlt]
    _ = Fintype.card Γ ^ (n - T) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hcompl]

open Classical in
lemma card_bad_le {Γ : Type} [Fintype Γ] (ε : ℝ) (n : ℕ) :
    (Finset.univ.filter (fun s : Fin n → Γ => ¬ IsSelfMatching ε s)).card ≤
      (n.choose ⌈ε * n⌉₊) ^ 2 * Fintype.card Γ ^ (n - ⌈ε * n⌉₊) := by
  classical
  set T := ⌈ε * n⌉₊
  set S := Finset.univ.filter (fun f : Fin T → Fin n => StrictMono f)
  set A : (Fin T → Fin n) × (Fin T → Fin n) → Finset (Fin n → Γ) := fun p =>
    Finset.univ.filter (fun s : Fin n → Γ => (∀ l, p.1 l ≠ p.2 l) ∧ ∀ l, s (p.1 l) = s (p.2 l))
  have hsub : Finset.univ.filter (fun s : Fin n → Γ => ¬ IsSelfMatching ε s) ⊆
      (S ×ˢ S).biUnion A := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsSelfMatching, not_not] at hs
    obtain ⟨t, ht, i, j, hi, hj, hne, heq⟩ := hs
    have hTt : T ≤ t := Nat.ceil_le.2 ht
    rw [Finset.mem_biUnion]
    refine ⟨(i ∘ Fin.castLE hTt, j ∘ Fin.castLE hTt), ?_, ?_⟩
    · simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hi.comp (Fin.strictMono_castLE hTt), hj.comp (Fin.strictMono_castLE hTt)⟩
    · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp]
      exact ⟨fun l => hne _, fun l => heq _⟩
  calc _ ≤ ((S ×ˢ S).biUnion A).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ S ×ˢ S, (A p).card := Finset.card_biUnion_le
    _ ≤ ∑ p ∈ S ×ˢ S, Fintype.card Γ ^ (n - T) := by
        apply Finset.sum_le_sum
        intro p hp
        simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact card_pair_le p.1 p.2 hp.1 hp.2
    _ = S.card ^ 2 * Fintype.card Γ ^ (n - T) := by
        rw [Finset.sum_const, Finset.card_product, smul_eq_mul, sq]
    _ ≤ _ := by
        gcongr
        exact card_strictMono_le T n

lemma choose_sq_le (n T : ℕ) (ε G : ℝ) (hε : 0 < ε) (hT : ε * n ≤ T)
    (hG : 2 * Real.exp 2 * ε ^ (-2 : ℤ) ≤ G) :
    ((n.choose T : ℕ) : ℝ) ^ 2 ≤ (G / 2) ^ T := by
  rcases Nat.eq_zero_or_pos T with rfl | hT0
  · simp
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT0
  have h1 : ((n.choose T : ℕ) : ℝ) ≤ (Real.exp 1 / ε) ^ T := by
    have hc := Nat.choose_le_pow_div (α := ℝ) T n
    have hf := Real.pow_div_factorial_le_exp (T : ℝ) hTpos.le T
    have hfac : (0 : ℝ) < (T.factorial : ℝ) := by exact_mod_cast T.factorial_pos
    have hnT : (n : ℝ) / T ≤ 1 / ε := by
      rw [div_le_div_iff₀ hTpos hε]; linarith
    calc ((n.choose T : ℕ) : ℝ) ≤ (n : ℝ) ^ T / T.factorial := hc
      _ = ((n : ℝ) / T) ^ T * ((T : ℝ) ^ T / T.factorial) := by
          rw [div_pow]; field_simp
      _ ≤ ((n : ℝ) / T) ^ T * Real.exp T := by gcongr
      _ = ((n : ℝ) / T * Real.exp 1) ^ T := by
          rw [mul_pow, ← Real.exp_nat_mul, mul_one]
      _ ≤ (1 / ε * Real.exp 1) ^ T := by gcongr
      _ = (Real.exp 1 / ε) ^ T := by ring
  have hc0 : (0 : ℝ) ≤ ((n.choose T : ℕ) : ℝ) := by positivity
  calc ((n.choose T : ℕ) : ℝ) ^ 2 ≤ ((Real.exp 1 / ε) ^ T) ^ 2 := by gcongr
    _ = (Real.exp 2 * ε ^ (-2 : ℤ)) ^ T := by
        rw [← pow_mul, mul_comm T 2, pow_mul, div_pow, ← Real.exp_nat_mul]
        congr 1
        rw [zpow_neg, zpow_ofNat]; norm_num; ring
    _ ≤ (G / 2) ^ T := by
        gcongr
        linarith

end EditPRCProp314

theorem solution (Γ : Type) [Fintype Γ] (ε : ℝ)
    (hΓ : 2 * Real.exp 2 * ε ^ (-2 : ℤ) ≤ (Fintype.card Γ : ℝ)) (n : ℕ) :
    1 - (2 : ℝ) ^ (-(ε * n)) ≤
      EditPRC.Boost.unifProb (fun s : Fin n → Γ => EditPRC.Boost.IsSelfMatching ε s) := by
  classical
  unfold EditPRC.Boost.unifProb
  by_cases hε : ε ≤ 0
  · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (-(ε * n)) :=
      Real.one_le_rpow (by norm_num) (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have h2 : (0 : ℝ) ≤ _ := div_nonneg (Nat.cast_nonneg
      (Finset.univ.filter (fun s : Fin n → Γ => EditPRC.Boost.IsSelfMatching ε s)).card)
      (Nat.cast_nonneg (Fintype.card (Fin n → Γ)))
    convert le_trans (by linarith : 1 - (2 : ℝ) ^ (-(ε * n)) ≤ 0) h2
  push Not at hε
  set G : ℕ := Fintype.card Γ with hGdef
  set T := ⌈ε * n⌉₊ with hTdef
  have hGpos : (0 : ℝ) < G := lt_of_lt_of_le (by positivity) hΓ
  have hGn : Fintype.card (Fin n → Γ) = G ^ n := by simp [G]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n → Γ))) (fun s => EditPRC.Boost.IsSelfMatching ε s)
  have hbad := EditPRCProp314.card_bad_le (Γ := Γ) ε n
  set good := (Finset.univ.filter (fun s : Fin n → Γ => EditPRC.Boost.IsSelfMatching ε s)).card
  set bad := (Finset.univ.filter (fun s : Fin n → Γ => ¬ EditPRC.Boost.IsSelfMatching ε s)).card
  rw [Finset.card_univ, hGn] at hsplit
  have hGnpos : (0 : ℝ) < (G : ℝ) ^ n := pow_pos hGpos n
  have hgood : (good : ℝ) = (G : ℝ) ^ n - bad := by
    have : ((good + bad : ℕ) : ℝ) = ((G ^ n : ℕ) : ℝ) := by rw [hsplit]
    push_cast at this; linarith
  -- key bound: bad ≤ 2^{-εn} G^n
  have hkey : (bad : ℝ) ≤ (2 : ℝ) ^ (-(ε * n)) * (G : ℝ) ^ n := by
    have hb : (bad : ℝ) ≤ ((n.choose T : ℕ) : ℝ) ^ 2 * (G : ℝ) ^ (n - T) := by
      exact_mod_cast hbad
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(ε * n)) := Real.rpow_pos_of_pos (by norm_num) _
    rcases le_or_gt T n with hTn | hTn
    · have hc := EditPRCProp314.choose_sq_le n T ε G hε (Nat.le_ceil _) hΓ
      have h2 : ((2 : ℝ) ^ T)⁻¹ ≤ (2 : ℝ) ^ (-(ε * n)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.le_ceil (ε * n)])
      have hsplitG : (G : ℝ) ^ n = (G : ℝ) ^ (n - T) * (G : ℝ) ^ T := by
        rw [← pow_add, Nat.sub_add_cancel hTn]
      calc (bad : ℝ) ≤ ((n.choose T : ℕ) : ℝ) ^ 2 * (G : ℝ) ^ (n - T) := hb
        _ ≤ ((G : ℝ) / 2) ^ T * (G : ℝ) ^ (n - T) := by gcongr
        _ = ((2 : ℝ) ^ T)⁻¹ * (G : ℝ) ^ n := by
            rw [hsplitG, div_pow]; field_simp
        _ ≤ (2 : ℝ) ^ (-(ε * n)) * (G : ℝ) ^ n := by gcongr
    · rw [Nat.choose_eq_zero_of_lt hTn] at hb
      simp at hb
      have : (bad : ℝ) = 0 := by exact_mod_cast hb
      rw [this]; positivity
  rw [hGn]; push_cast
  rw [hgood, le_div_iff₀ hGnpos]
  nlinarith
