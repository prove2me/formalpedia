-- Prove2me | solution 1 for FoundationsML.MultiClass.multiway_tree_growth_boosting_index_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:15:59.066833+00:00
-- url     : https://prove2.me/submissions/44173913-46d2-4565-8cc9-20953e3e22a1

import Mathlib
import Theorems.hex_8a.hex_d8.Thm_FoundationsML_MultiClass_multiway_tree_growth_global_safety_bound
import Theorems.hex_d9.hex_2a.Thm_FoundationsML_MultiClass_multiway_tree_growth_safe_vw_tree_index_bound
import Theorems.hex_2d.hex_ce.Thm_FoundationsML_MultiClass_binary_tree_growth_index_power_decay

open Finset

theorem solution (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (n : ℕ) (hn : 0 < n)
    (parent : Fin n → Fin n) (hpar : ∀ c : Fin n, c ≠ ⟨0, hn⟩ → parent c < c)
    (w : Fin n → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hw1 : w ⟨0, hn⟩ ≤ 1)
    (τ : Fin n → ℕ) (J : ℕ) (s : ℝ) (hs : 0 < s) :
    let e : ℕ → ℝ := fun j => ∏ i ∈ range (j - 1), (1 - γ / (i + 1))
    let g : ℕ → ℝ := fun k => (1 - e k) / γ
    -- the final tree: node `⟨0, hn⟩` is the root, `kids m` the children of `m`, weights `w = p I(q)`
    let kids : Fin n → Finset (Fin n) := fun m => univ.filter fun c => c ≠ ⟨0, hn⟩ ∧ parent c = m
    -- the leaves of the tree grown before step `t`; step `τ m` expands the internal node `m`
    let leaves : ℕ → Finset (Fin n) := fun t =>
      univ.filter fun x => (x = ⟨0, hn⟩ ∨ τ (parent x) < t) ∧ (kids x = ∅ ∨ t ≤ τ x)
    (∀ a b, (kids a).Nonempty → (kids b).Nonempty → τ a = τ b → a = b) →
    (∀ a, (kids a).Nonempty → τ a < J) →
    (∀ t < J, ∃ a, (kids a).Nonempty ∧ τ a = t) →
    (∀ c, (kids c).Nonempty → c ≠ ⟨0, hn⟩ → τ (parent c) < τ c) →
    -- the expanded leaf maximizes the weight `p_l I(q_l)` among the current leaves
    (∀ m, (kids m).Nonempty → ∀ x ∈ leaves (τ m), w x ≤ w m) →
    -- `γ`-boosting: the chosen branch (with `|R_h| ≥ 2`) satisfies `p_l Δ(S_l, h) ≥ γ g(|R_h|) p_l I(q_l)`
    (∀ m, (kids m).Nonempty → 2 ≤ (kids m).card ∧
      γ * g (kids m).card * w m ≤ w m - ∑ c ∈ kids m, w c) →
    -- acceptability for target size `s`
    (∀ m, (kids m).Nonempty → (kids m).card = 2 ∨
      ((leaves (τ m)).card : ℝ) < e (kids m).card * s * γ / (2 * (kids m).card)) →
    -- the loop has stopped: `|T| ≥ s`
    s ≤ ((leaves J).card : ℝ) →
    -- `I(T) ≤ e(|T|) ≤ |T|^{-γ}`
    ∑ l ∈ univ.filter (fun l => kids l = ∅), w l ≤ e (univ.filter fun l => kids l = ∅).card ∧
      e (univ.filter fun l => kids l = ∅).card ≤
        ((univ.filter fun l => kids l = ∅).card : ℝ) ^ (-γ) := by
  intro e g kids leaves hτinj hτlt hτsurj hτpar hbf hboost hacc hstop
  classical
  set root : Fin n := ⟨0, hn⟩ with hroot
  -- facts about `e`
  have hfac : ∀ i : ℕ, 0 < 1 - γ / ((i : ℝ) + 1) := by
    intro i
    have : γ / ((i : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]; have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
    linarith
  have hepos : ∀ j, 0 < e j := fun j => prod_pos fun i _ => hfac i
  have hesucc : ∀ j, 1 ≤ j → e (j + 1) = (1 - γ / j) * e j := by
    intro j hj
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    simp only [e, show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega, prod_range_succ]
    push_cast; ring
  have he1 : e 1 = 1 := by simp [e]
  have he2 : e 2 = 1 - γ := by simp [e]
  have hanti : ∀ a b, 1 ≤ a → a ≤ b → e b ≤ e a := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have hj1 : 1 ≤ j := le_trans ha hj
      rw [hesucc j hj1]
      have : 0 ≤ γ / j := by positivity
      have := hepos j
      nlinarith
  have hele1 : ∀ k, 1 ≤ k → e k ≤ 1 := fun k hk => he1 ▸ hanti 1 k le_rfl hk
  have arith : ∀ N K E : ℝ, 1 ≤ N → 3 ≤ K → 0 < E → E ≤ 1 - γ → N < E * s * γ / (2 * K) →
      N + K - 1 < s / 6 := by
    intro N K E hN hK hE hE1 hacc2
    rw [lt_div_iff₀ (by positivity)] at hacc2
    have hEγ : E * γ ≤ 1 / 4 := by
      nlinarith [sq_nonneg (γ - 1 / 2), mul_le_mul_of_nonneg_right hE1 hγ0.le]
    have hEs : E * s * γ ≤ s / 4 := by nlinarith
    have h1 : N * (2 * K) < s / 4 := by linarith
    have h2 : 2 * K < s / 4 := by nlinarith
    have h3 : N * 6 ≤ N * (2 * K) := by nlinarith
    nlinarith
  -- tree facts
  have hmemkids : ∀ c m, c ∈ kids m ↔ c ≠ root ∧ parent c = m := by
    intro c m; simp [kids, hroot]
  have hpi : ∀ c, c ≠ root → (kids (parent c)).Nonempty :=
    fun c hc => ⟨c, (hmemkids c _).2 ⟨hc, rfl⟩⟩
  have hmemL : ∀ t x, x ∈ leaves t ↔ (x = root ∨ τ (parent x) < t) ∧ (kids x = ∅ ∨ t ≤ τ x) := by
    intro t x; simp [leaves, hroot]
  have hloc : ∀ m, (kids m).Nonempty → 2 ≤ (kids m).card ∧ ∑ c ∈ kids m, w c ≤ e (kids m).card * w m := by
    intro m hm
    obtain ⟨h2, hb⟩ := hboost m hm
    refine ⟨h2, ?_⟩
    have : γ * g (kids m).card = 1 - e (kids m).card := by
      simp only [g]; field_simp
    rw [this] at hb; linarith
  have hchild : ∀ c, c ≠ root → w c ≤ w (parent c) := by
    intro c hc
    have hm := hpi c hc
    have h1 : w c ≤ ∑ x ∈ kids (parent c), w x :=
      single_le_sum (fun x _ => hw0 x) ((hmemkids c _).2 ⟨hc, rfl⟩)
    have h2 := (hloc _ hm).2
    have h3 := hele1 (kids (parent c)).card (by have := (hloc _ hm).1; omega)
    have h4 := hw0 (parent c)
    nlinarith
  -- the node expanded at step `t`
  let U : ℕ → Fin n := fun t => if h : ∃ a, (kids a).Nonempty ∧ τ a = t then h.choose else root
  have hU : ∀ t < J, (kids (U t)).Nonempty ∧ τ (U t) = t := by
    intro t ht
    have h := hτsurj t ht
    simp only [U, dif_pos h]
    exact h.choose_spec
  have hUmem : ∀ t < J, U t ∈ leaves t := by
    intro t ht
    obtain ⟨hi, hτ⟩ := hU t ht
    rw [hmemL]
    refine ⟨?_, Or.inr hτ.ge⟩
    by_cases hr : U t = root
    · exact Or.inl hr
    · exact Or.inr ((hτpar _ hi hr).trans_eq hτ)
  have hdisj : ∀ t < J, Disjoint ((leaves t).erase (U t)) (kids (U t)) := by
    intro t ht
    rw [disjoint_left]; intro x hx hxk
    obtain ⟨hxr, hxp⟩ := (hmemkids x _).1 hxk
    rcases ((hmemL t x).1 (mem_of_mem_erase hx)).1 with h | h
    · exact hxr h
    · rw [hxp, (hU t ht).2] at h; exact lt_irrefl _ h
  have hLstep : ∀ t (ht : t < J), leaves (t + 1) = ((leaves t).erase (U t)).disjUnion (kids (U t)) (hdisj t ht) := by
    intro t ht
    obtain ⟨hui, huτ⟩ := hU t ht
    ext x
    rw [mem_disjUnion, mem_erase, hmemL, hmemL, hmemkids]
    constructor
    · rintro ⟨hp, hk⟩
      by_cases hpt : x = root ∨ τ (parent x) < t
      · left
        refine ⟨fun hxu => ?_, hpt, ?_⟩
        · subst hxu
          rcases hk with h | h
          · exact (not_nonempty_iff_eq_empty.2 h) hui
          · omega
        · rcases hk with h | h
          · exact Or.inl h
          · exact Or.inr (by omega)
      · right
        push Not at hpt
        refine ⟨hpt.1, ?_⟩
        rcases hp with h | h
        · exact absurd h hpt.1
        · have heq : τ (parent x) = t := by omega
          exact hτinj _ _ (hpi x hpt.1) hui (heq.trans huτ.symm)
    · rintro (⟨hxu, hp, hk⟩ | ⟨hxr, hxp⟩)
      · refine ⟨hp.imp id (fun h => by omega), ?_⟩
        rcases hk with h | h
        · exact Or.inl h
        · by_cases hxi : (kids x).Nonempty
          · right
            rcases Nat.lt_or_ge t (τ x) with h' | h'
            · omega
            · exact absurd (hτinj _ _ hxi hui (by omega)) hxu
          · exact Or.inl (not_nonempty_iff_eq_empty.1 hxi)
      · refine ⟨Or.inr (by rw [hxp, huτ]; omega), ?_⟩
        by_cases hxi : (kids x).Nonempty
        · right
          have := hτpar x hxi hxr
          rw [hxp, huτ] at this; omega
        · exact Or.inl (not_nonempty_iff_eq_empty.1 hxi)
  have hnstep : ∀ t < J, (leaves (t + 1)).card + 1 = (leaves t).card + (kids (U t)).card := by
    intro t ht
    rw [hLstep t ht, card_disjUnion, card_erase_of_mem (hUmem t ht)]
    have : 1 ≤ (leaves t).card := card_pos.2 ⟨_, hUmem t ht⟩
    omega
  have hIstep : ∀ t < J, ∑ x ∈ leaves (t + 1), w x =
      ∑ x ∈ leaves t, w x - w (U t) + ∑ c ∈ kids (U t), w c := by
    intro t ht
    rw [hLstep t ht, sum_disjUnion, sum_erase_eq_sub (hUmem t ht)]
  have hLJ : leaves J = univ.filter (fun l => kids l = ∅) := by
    ext x
    rw [hmemL, mem_filter]
    simp only [mem_univ, true_and]
    constructor
    · rintro ⟨_, hk⟩
      rcases hk with h | h
      · exact h
      · by_contra hne
        have := hτlt x (nonempty_iff_ne_empty.2 hne); omega
    · intro hl
      refine ⟨?_, Or.inl hl⟩
      by_cases hr : x = root
      · exact Or.inl hr
      · exact Or.inr (hτlt _ (hpi x hr))
  -- every final leaf has an ancestor among the leaves of each intermediate tree
  have hanc : ∀ l, kids l = ∅ → ∀ t ≤ J, ∃ a ∈ leaves t, w l ≤ w a := by
    intro l hl
    have key : ∀ d ≤ J, ∃ a ∈ leaves (J - d), w l ≤ w a := by
      intro d
      induction d with
      | zero => intro _; exact ⟨l, by rw [Nat.sub_zero, hLJ]; simp [hl], le_rfl⟩
      | succ d ih =>
        intro hd
        obtain ⟨a, ha, hla⟩ := ih (by omega)
        have ht : J - (d + 1) < J := by omega
        have hJ : J - d = J - (d + 1) + 1 := by omega
        rw [hJ, hLstep _ ht, mem_disjUnion] at ha
        rcases ha with ha | ha
        · exact ⟨a, mem_of_mem_erase ha, hla⟩
        · obtain ⟨har, hap⟩ := (hmemkids a _).1 ha
          refine ⟨U (J - (d + 1)), hUmem _ ht, le_trans hla ?_⟩
          rw [← hap]; exact hchild a har
    intro t ht
    have := key (J - t) (by omega)
    rwa [show J - (J - t) = t by omega] at this
  have hmself : ∀ m, (kids m).Nonempty → m ∈ leaves (τ m) := by
    intro m hm
    rw [hmemL]
    refine ⟨?_, Or.inr le_rfl⟩
    by_cases hr : m = root
    · exact Or.inl hr
    · exact Or.inr (hτpar m hm hr)
  have hUτ : ∀ m, (kids m).Nonempty → U (τ m) = m := fun m hm =>
    hτinj _ _ (hU _ (hτlt m hm)).1 hm (hU _ (hτlt m hm)).2
  -- global safety (Lemma 5.4)
  have hglob : ∀ l m, kids l = ∅ → (kids m).Nonempty →
      w l ≤ e ((kids m).card - 1) * w m / (((kids m).card - 1 : ℕ) : ℝ) := by
    intro l m hl hm
    obtain ⟨a, ha, hla⟩ := hanc l hl (τ m) (hτlt m hm).le
    have hk2 := (hloc m hm).1
    by_cases hk : (kids m).card = 2
    · rw [hk, show 2 - 1 = 1 by rfl, he1]; simp only [Nat.cast_one, div_one, one_mul]
      exact le_trans hla (hbf m hm a ha)
    have hacc' := (hacc m hm).resolve_left hk
    have hk3 : 3 ≤ (kids m).card := by omega
    set t0 := τ m with ht0
    have ht0J : t0 < J := hτlt m hm
    set J' := J - t0 with hJ'
    set I' : ℕ → ℝ := fun j => ∑ x ∈ leaves (t0 + j), w x with hI'
    set u' : ℕ → ℝ := fun j => w (U (t0 + j)) with hu'
    set B := (range J').filter (fun j => (kids (U (t0 + j))).card = 2) with hBdef
    have hBsub : B ⊆ range J' := filter_subset _ _
    have hdec : ∀ j < J', I' (j + 1) ≤ I' j - (if j ∈ B then γ * u' j else 0) := by
      intro j hj
      have ht : t0 + j < J := by omega
      show ∑ x ∈ leaves (t0 + j + 1), w x ≤ _
      rw [hIstep _ ht]
      obtain ⟨hi, _⟩ := hU _ ht
      have hl2 := (hloc _ hi).2
      have hl1 := (hloc _ hi).1
      have hwu := hw0 (U (t0 + j))
      by_cases hjB : j ∈ B
      · rw [if_pos hjB]
        have h2 : (kids (U (t0 + j))).card = 2 := (mem_filter.1 hjB).2
        rw [h2, he2] at hl2
        show _ ≤ ∑ x ∈ leaves (t0 + j), w x - γ * w (U (t0 + j))
        linarith
      · rw [if_neg hjB]
        have h1 := hele1 (kids (U (t0 + j))).card (by omega)
        show _ ≤ ∑ x ∈ leaves (t0 + j), w x - 0
        nlinarith
    have hu : ∀ j ∈ B, w l ≤ u' j := by
      intro j hj
      have hj' : j < J' := mem_range.1 (mem_filter.1 hj).1
      have ht : t0 + j < J := by omega
      obtain ⟨b, hb, hlb⟩ := hanc l hl (t0 + j) ht.le
      obtain ⟨hi, hτu⟩ := hU _ ht
      have := hbf (U (t0 + j)) hi b (by rw [hτu]; exact hb)
      exact le_trans hlb this
    have hIJ : 0 ≤ I' J' := sum_nonneg fun x _ => hw0 x
    have hn' : (0 : ℝ) < (leaves t0).card := by
      exact_mod_cast card_pos.2 ⟨m, hmself m hm⟩
    have hwm : I' 0 / (leaves t0).card ≤ w m := by
      show (∑ x ∈ leaves (t0 + 0), w x) / _ ≤ _
      rw [add_zero, div_le_iff₀ hn']
      have := sum_le_card_nsmul (leaves t0) w (w m) (fun x hx => hbf m hm x hx)
      rw [nsmul_eq_mul] at this; linarith
    have hBcard : s / 2 ≤ (B.card : ℝ) := by
      set S := (range J').filter (fun j => (kids (U (t0 + j))).card ≠ 2) with hS
      have h0S : 0 ∈ S := by
        rw [hS, mem_filter, mem_range]; refine ⟨by omega, ?_⟩
        rw [add_zero, hUτ m hm]; exact hk
      have hSne : S.Nonempty := ⟨0, h0S⟩
      have hjsS : S.max' hSne ∈ S := max'_mem S hSne
      set js := S.max' hSne with hjs
      have hjsJ : js < J' := mem_range.1 (mem_filter.1 hjsS).1
      set ts := t0 + js with hts
      have htsJ : ts < J := by omega
      obtain ⟨hsi, hsτ⟩ := hU ts htsJ
      have hks : (kids (U ts)).card ≠ 2 := (mem_filter.1 hjsS).2
      have hks3 : 3 ≤ (kids (U ts)).card := by have := (hloc _ hsi).1; omega
      have haccs := (hacc (U ts) hsi).resolve_left hks
      rw [hsτ] at haccs
      have hbin : ∀ t, ts < t → t < J → (kids (U t)).card = 2 := by
        intro t h1 h2
        by_contra hne
        have hmem : t - t0 ∈ S := by
          rw [hS, mem_filter, mem_range]; refine ⟨by omega, ?_⟩
          rw [show t0 + (t - t0) = t by omega]; exact hne
        have := le_max' S _ hmem
        omega
      have hcount : ∀ d, ts + 1 + d ≤ J →
          (leaves (ts + 1 + d)).card = (leaves (ts + 1)).card + d := by
        intro d
        induction d with
        | zero => intro _; rfl
        | succ d ih =>
          intro hd
          have h := hnstep (ts + 1 + d) (by omega)
          rw [hbin _ (by omega) (by omega)] at h
          rw [show ts + 1 + (d + 1) = ts + 1 + d + 1 by omega]
          have := ih (by omega); omega
      have hJcount := hcount (J - ts - 1) (by omega)
      rw [show ts + 1 + (J - ts - 1) = J by omega] at hJcount
      have hns := hnstep ts htsJ
      have hN1 : 1 ≤ (leaves ts).card := card_pos.2 ⟨_, hUmem ts htsJ⟩
      have hKR : (3 : ℝ) ≤ ((kids (U ts)).card : ℝ) := by exact_mod_cast hks3
      have hNR : (1 : ℝ) ≤ ((leaves ts).card : ℝ) := by exact_mod_cast hN1
      have hEle : e (kids (U ts)).card ≤ 1 - γ := by
        rw [← he2]; exact hanti 2 _ (by norm_num) (by omega)
      have hsmall := arith _ _ _ hNR hKR (hepos _) hEle haccs
      have hBsup : Ioo js J' ⊆ B := by
        intro j hj
        rw [mem_Ioo] at hj
        rw [hBdef, mem_filter, mem_range]
        exact ⟨hj.2, hbin _ (by omega) (by omega)⟩
      have hcardB : J' - js - 1 ≤ B.card := by
        have := card_le_card hBsup
        rw [Nat.card_Ioo] at this; omega
      have hstopN : s ≤ ((leaves J).card : ℝ) := hstop
      rw [hJcount] at hstopN
      have e2 : ((leaves (ts + 1)).card : ℝ) + 1 = (leaves ts).card + (kids (U ts)).card := by
        exact_mod_cast hns
      have e1 : J - ts - 1 = J' - js - 1 := by omega
      rw [e1] at hstopN
      push_cast at hstopN
      calc s / 2 ≤ ((J' - js - 1 : ℕ) : ℝ) := by linarith
        _ ≤ B.card := by exact_mod_cast hcardB
    have hM := (FoundationsML.MultiClass.multiway_tree_growth_global_safety_bound γ hγ0 hγ1 s hs
      (kids m).card hk3 J' I' u' B hBsub hBcard (w l) (hw0 l) hu hdec hIJ
      ((leaves t0).card : ℝ) hn' (w m) hwm hacc').2
    have hcast : (((kids m).card - 1 : ℕ) : ℝ) = ((kids m).card : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hcast]; exact hM
  refine ⟨FoundationsML.MultiClass.multiway_tree_growth_safe_vw_tree_index_bound γ hγ0 hγ1 n hn
    parent hpar w hw0 hw1 hloc hglob, ?_⟩
  -- `e(N) ≤ N^{-γ}` (Theorem 3.2 applied to the zero sequence)
  have hpow := FoundationsML.MultiClass.binary_tree_growth_index_power_decay γ hγ0.le hγ1.le
    (fun _ _ => 0) (fun _ _ => le_rfl) (by simp) (fun _ => 0) (fun _ _ => le_rfl) (by simp)
  have hN : 1 ≤ (univ.filter fun l => kids l = ∅).card := by
    rw [← hLJ]
    have : (0 : ℝ) < (leaves J).card := lt_of_lt_of_le hs hstop
    exact_mod_cast this
  have h := (hpow ((univ.filter fun l => kids l = ∅).card - 1)).2
  rw [Nat.sub_add_cancel hN] at h
  have hc : (((univ.filter fun l => kids l = ∅).card - 1 : ℕ) : ℝ) + 1 =
      ((univ.filter fun l => kids l = ∅).card : ℝ) := by
    rw [Nat.cast_sub hN]; simp
  rw [hc] at h
  exact h
