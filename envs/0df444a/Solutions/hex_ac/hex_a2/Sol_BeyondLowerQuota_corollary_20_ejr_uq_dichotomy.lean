-- Prove2me | solution 1 for BeyondLowerQuota.corollary_20_ejr_uq_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:48:25.720348+00:00
-- url     : https://prove2.me/submissions/0a09b9ed-927e-42cd-874a-88698f6f00b4

import Mathlib
import Theorems.hex_f4.hex_9e.Thm_BeyondLowerQuota_proposition_19_proportional_elimination
import Theorems.hex_3f.hex_6f.Thm_BeyondLowerQuota_lemma_9_uqer_juq_invariant
import Theorems.hex_07.hex_7c.Thm_BeyondLowerQuota_lemma_10_uqer_ejr_plus_invariant
open BeyondLowerQuota
namespace BLQ_C20
lemma iterate_until {α : Type*} (F : α → α) (P : α → Prop) (μ : α → ℕ)
    (hμ : ∀ x, ¬ P x → μ (F x) < μ x) (x : α) :
    ∃ r, P (F^[r] x) ∧ ∀ j < r, ¬ P (F^[j] x) := by
  classical
  have hex : ∃ t, P (F^[t] x) := by
    by_contra hno
    push Not at hno
    have key : ∀ t, μ (F^[t] x) + t ≤ μ x := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have := hμ _ (hno t)
        rw [Function.iterate_succ_apply']
        omega
    have := key (μ x + 1)
    omega
  exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
namespace R20
variable (E : Election V C)
lemma mem_supporters (c : C) (i : V) : i ∈ E.supporters c ↔ c ∈ E.A i := by
  simp [Election.supporters]
lemma card_V_pos (E' : Election V C) : 0 < Fintype.card V := by
  have hC : 0 < Fintype.card C := lt_of_lt_of_le E'.one_le_k E'.k_le_card
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp hC
  obtain ⟨i, -⟩ := E'.supported c
  exact Fintype.card_pos_iff.mpr ⟨i⟩
lemma sat_mono {W W' : Finset C} (h : W ⊆ W') (i : V) : E.sat W i ≤ E.sat W' i := by
  unfold Election.sat
  exact Finset.card_le_card (Finset.inter_subset_inter_left h)
lemma quota_mono {N₁ N₂ : Finset V} (h : N₁.card ≤ N₂.card) : E.quota N₁ ≤ E.quota N₂ := by
  unfold Election.quota
  have hn : (0 : ℝ) ≤ Fintype.card V := by positivity
  have : (N₁.card : ℝ) ≤ N₂.card := by exact_mod_cast h
  have hk : (0 : ℝ) ≤ E.k := by positivity
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this hk) hn
theorem gjcr_card_le (Ws : ℕ → Finset C) (r : ℕ) (h0 : Ws 0 = ∅)
    (hstep : ∀ j < r, E.GJCRStep (Ws j) (Ws (j + 1))) : (Ws r).card ≤ E.k := by
  classical
  have hCne : Nonempty C := Fintype.card_pos_iff.mp (lt_of_lt_of_le E.one_le_k E.k_le_card)
  have hst : ∀ j, ∃ d : C, ∃ N' : Finset V, j < r →
      (E.IsEJRViolation (Ws j) d N' ∧
        (∀ d' N'', E.IsEJRViolation (Ws j) d' N'' → N''.card ≤ N'.card) ∧
        Ws (j + 1) = insert d (Ws j)) := by
    intro j
    by_cases hj : j < r
    · obtain ⟨d, N', h1, h2, h3⟩ := hstep j hj
      exact ⟨d, N', fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨Classical.arbitrary _, ∅, fun h => absurd h hj⟩
  choose d N hdN using hst
  have hsub1 : ∀ j < r, Ws j ⊆ Ws (j + 1) := by
    intro j hj; rw [(hdN j hj).2.2]; exact Finset.subset_insert _ _
  have hmono : ∀ j j', j ≤ j' → j' ≤ r → Ws j ⊆ Ws j' := by
    intro j j' hjj' hj'
    induction j', hjj' using Nat.le_induction with
    | base => exact le_refl _
    | succ j' hle ih => exact (ih (by omega)).trans (hsub1 j' (by omega))
  have hsize1 : ∀ j, j + 1 < r → (N (j + 1)).card ≤ (N j).card := by
    intro j hj
    obtain ⟨⟨hdn, hsubN, hne, hlt⟩, -, -⟩ := hdN (j + 1) hj
    have hviol : E.IsEJRViolation (Ws j) (d (j + 1)) (N (j + 1)) := by
      refine ⟨fun h => hdn (hsub1 j (by omega) h), hsubN, hne, fun i hi => ?_⟩
      have := sat_mono E (hsub1 j (by omega)) i
      have := hlt i hi
      omega
    exact (hdN j (by omega)).2.1 _ _ hviol
  have hsize : ∀ j j', j ≤ j' → j' < r → (N j').card ≤ (N j).card := by
    intro j j' hjj' hj'
    induction j', hjj' using Nat.le_induction with
    | base => exact le_refl _
    | succ j' hle ih => exact (hsize1 j' hj').trans (ih (by omega))
  set ℓ : ℕ → ℤ := fun j => ⌊E.quota (N j)⌋ with hℓ
  have hℓpos : ∀ j < r, 1 ≤ ℓ j := by
    intro j hj
    obtain ⟨⟨-, -, hne, hlt⟩, -, -⟩ := hdN j hj
    obtain ⟨i, hi⟩ := hne
    have := hlt i hi
    show 1 ≤ ⌊E.quota (N j)⌋
    omega
  have hℓmono : ∀ j j', j ≤ j' → j' < r → ℓ j' ≤ ℓ j := by
    intro j j' hjj' hj'
    exact Int.floor_le_floor (quota_mono E (hsize j j' hjj' hj'))
  have hsat : ∀ i j, j ≤ r →
      ((Finset.range j).filter (fun t => i ∈ N t)).card ≤ E.sat (Ws j) i := by
    intro i j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have ih := ih (by omega)
      rw [Finset.range_add_one, Finset.filter_insert]
      obtain ⟨⟨hdn, hsubN, -, -⟩, -, hW⟩ := hdN j (by omega)
      by_cases hiN : i ∈ N j
      · rw [if_pos hiN, Finset.card_insert_of_notMem (by simp)]
        have hdA : d j ∈ E.A i := (mem_supporters E _ _).1 (hsubN hiN)
        have : E.sat (Ws (j + 1)) i = E.sat (Ws j) i + 1 := by
          unfold Election.sat
          rw [hW, Finset.inter_insert_of_mem hdA, Finset.card_insert_of_notMem]
          exact fun h => hdn (Finset.mem_inter.mp h).2
        omega
      · rw [if_neg hiN]
        exact ih.trans (sat_mono E (hsub1 j (by omega)) i)
  have hcharge : ∀ i, ∑ t ∈ (Finset.range r).filter (fun t => i ∈ N t), (1 / (ℓ t : ℝ)) ≤ 1 := by
    intro i
    set T := (Finset.range r).filter (fun t => i ∈ N t) with hT
    rcases T.eq_empty_or_nonempty with hTe | hTne
    · rw [hTe]; simp
    · set ts := T.max' hTne
      have hts : ts ∈ T := T.max'_mem hTne
      have htsr : ts < r := Finset.mem_range.mp (Finset.mem_filter.mp hts).1
      have htsi : i ∈ N ts := (Finset.mem_filter.mp hts).2
      have hprev : (Finset.range ts).filter (fun t => i ∈ N t) = T.erase ts := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, hT]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega, h2⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨?_, h3⟩
          have : t ≤ ts := T.le_max' t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, h3⟩)
          omega
      have hcnt := hsat i ts htsr.le
      rw [hprev, Finset.card_erase_of_mem hts] at hcnt
      have hlt := (hdN ts htsr).1.2.2.2 i htsi
      have hJ : (T.card : ℤ) ≤ ℓ ts := by
        have : (T.card - 1 : ℕ) + 1 = T.card := Nat.sub_add_cancel (Finset.card_pos.mpr hTne)
        show (T.card : ℤ) ≤ ⌊E.quota (N ts)⌋
        omega
      have hJpos : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.mpr hTne
      calc ∑ t ∈ T, (1 / (ℓ t : ℝ)) ≤ ∑ _t ∈ T, (1 / (T.card : ℝ)) := by
            apply Finset.sum_le_sum
            intro t ht
            have htr : t < r := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
            have htle : t ≤ ts := T.le_max' t ht
            have h1 : (T.card : ℤ) ≤ ℓ t := hJ.trans (hℓmono t ts htle htsr)
            have h1' : (T.card : ℝ) ≤ (ℓ t : ℝ) := by exact_mod_cast h1
            exact one_div_le_one_div_of_le hJpos h1'
        _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast card_V_pos E
  have hk : (0 : ℝ) < E.k := by exact_mod_cast E.one_le_k
  have hstepcost : ∀ t < r, (1 : ℝ) ≤ (E.k : ℝ) / Fintype.card V * ((N t).card * (1 / (ℓ t : ℝ))) := by
    intro t ht
    have h1 : (1 : ℝ) ≤ ℓ t := by exact_mod_cast hℓpos t ht
    have h2 : (ℓ t : ℝ) ≤ E.quota (N t) := Int.floor_le _
    unfold Election.quota at h2
    rw [le_div_iff₀ hn] at h2
    have : (E.k : ℝ) / Fintype.card V * ((N t).card * (1 / (ℓ t : ℝ))) =
        (E.k * (N t).card) / (Fintype.card V * ℓ t) := by field_simp
    rw [this, le_div_iff₀ (by positivity)]
    linarith
  have hr : (r : ℝ) ≤ E.k := by
    calc (r : ℝ) = ∑ _t ∈ Finset.range r, (1 : ℝ) := by simp
      _ ≤ ∑ t ∈ Finset.range r, (E.k : ℝ) / Fintype.card V * ((N t).card * (1 / (ℓ t : ℝ))) :=
          Finset.sum_le_sum (fun t ht => hstepcost t (Finset.mem_range.mp ht))
      _ = (E.k : ℝ) / Fintype.card V *
            ∑ i : V, ∑ t ∈ (Finset.range r).filter (fun t => i ∈ N t), (1 / (ℓ t : ℝ)) := by
          rw [← Finset.mul_sum]
          congr 1
          have : ∀ t, ((N t).card : ℝ) * (1 / (ℓ t : ℝ)) =
              ∑ i : V, if i ∈ N t then 1 / (ℓ t : ℝ) else 0 := by
            intro t
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
          simp_rw [this]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_filter]
      _ ≤ (E.k : ℝ) / Fintype.card V * ∑ _i : V, (1 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum (fun i _ => hcharge i)
      _ = E.k := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          field_simp
  have hcard : (Ws r).card ≤ r := by
    have : ∀ j ≤ r, (Ws j).card ≤ j := by
      intro j hj
      induction j with
      | zero => simp [h0]
      | succ j ih =>
        rw [(hdN j (by omega)).2.2]
        exact (Finset.card_insert_le _ _).trans (by have := ih (by omega); omega)
    exact this r le_rfl
  have : (r : ℝ) ≤ E.k := hr
  have : r ≤ E.k := by exact_mod_cast this
  omega
open Classical in
noncomputable def gjcrF (W : Finset C) : Finset C :=
  if h : ((Finset.univ : Finset (C × Finset V)).filter
      (fun p => E.IsEJRViolation W p.1 p.2)).Nonempty then
    insert (Classical.choose (Finset.exists_max_image _ (fun p : C × Finset V => p.2.card) h)).1 W
  else W
open Classical in
lemma gjcrF_step (W : Finset C) (hW : ¬ E.EJRPlus W) : E.GJCRStep W (gjcrF E W) := by
  have hne : ((Finset.univ : Finset (C × Finset V)).filter
      (fun p => E.IsEJRViolation W p.1 p.2)).Nonempty := by
    unfold Election.EJRPlus at hW
    push Not at hW
    obtain ⟨c, N', h⟩ := hW
    exact ⟨(c, N'), by simp [h]⟩
  obtain ⟨hmem, hmax⟩ := Classical.choose_spec
    (Finset.exists_max_image _ (fun p : C × Finset V => p.2.card) hne)
  unfold gjcrF
  rw [dif_pos hne]
  set p := Classical.choose (Finset.exists_max_image _ (fun p : C × Finset V => p.2.card) hne)
    with hp
  exact ⟨p.1, p.2, by simpa using hmem, fun d' N'' h => hmax (d', N'') (by simpa using h), rfl⟩
lemma gjcr_exists : ∃ W, E.GJCROutcome W := by
  classical
  obtain ⟨r, hr, hlt⟩ := iterate_until (gjcrF E) (fun W => E.EJRPlus W)
    (fun W => Fintype.card C - W.card) (by
      intro W hW
      have hstep := gjcrF_step E W hW
      obtain ⟨d, N', ⟨hd, -⟩, -, heq⟩ := hstep
      rw [heq, Finset.card_insert_of_notMem hd]
      have : (insert d W).card ≤ Fintype.card C := Finset.card_le_univ _
      rw [Finset.card_insert_of_notMem hd] at this
      omega) ∅
  refine ⟨(gjcrF E)^[r] ∅, fun j => (gjcrF E)^[j] ∅, r, by simp, fun j hj => ?_, hr, rfl⟩
  show E.GJCRStep ((gjcrF E)^[j] ∅) ((gjcrF E)^[j + 1] ∅)
  rw [Function.iterate_succ_apply']
  exact gjcrF_step E _ (hlt j hj)
open Classical in
noncomputable def perF (W : Finset C) : Finset C :=
  if h : ((Finset.univ : Finset C).filter (fun c => E.IsPEREligible W c)).Nonempty then
    W.erase (Classical.choose (Finset.exists_min_image _ (fun c => (E.supporters c).card) h))
  else W
open Classical in
lemma perF_step (W : Finset C) (hW : ∃ c, E.IsPEREligible W c) : E.PERStep W (perF E W) := by
  have hne : ((Finset.univ : Finset C).filter (fun c => E.IsPEREligible W c)).Nonempty := by
    obtain ⟨c, hc⟩ := hW; exact ⟨c, by simp [hc]⟩
  obtain ⟨hmem, hmin⟩ := Classical.choose_spec
    (Finset.exists_min_image _ (fun c => (E.supporters c).card) hne)
  unfold perF
  rw [dif_pos hne]
  set p := Classical.choose (Finset.exists_min_image _ (fun c => (E.supporters c).card) hne)
    with hp
  exact ⟨p, by simpa using hmem, fun c' h => hmin c' (by simpa using h), rfl⟩
lemma per_exists (W₀ : Finset C) : ∃ (Ws : ℕ → Finset C) (r : ℕ), Ws 0 = W₀ ∧
    (∀ j < r, E.PERStep (Ws j) (Ws (j + 1))) ∧ (∀ c, ¬ E.IsPEREligible (Ws r) c) := by
  classical
  obtain ⟨r, hr, hlt⟩ := iterate_until (perF E) (fun W => ∀ c, ¬ E.IsPEREligible W c)
    (fun W => W.card) (by
      intro W hW
      push Not at hW
      obtain ⟨c, hc, -, heq⟩ := perF_step E W hW
      rw [heq]
      exact Finset.card_erase_lt_of_mem hc.1) W₀
  refine ⟨fun j => (perF E)^[j] W₀, r, by simp, fun j hj => ?_, hr⟩
  show E.PERStep ((perF E)^[j] W₀) ((perF E)^[j + 1] W₀)
  rw [Function.iterate_succ_apply']
  have := hlt j hj
  push Not at this
  exact perF_step E _ this
lemma per_subset (Ws : ℕ → Finset C) (r : ℕ)
    (hstep : ∀ j < r, E.PERStep (Ws j) (Ws (j + 1))) : Ws r ⊆ Ws 0 := by
  have : ∀ j ≤ r, Ws j ⊆ Ws 0 := by
    intro j hj
    induction j with
    | zero => exact le_refl _
    | succ j ih =>
      obtain ⟨c, -, -, heq⟩ := hstep j (by omega)
      rw [heq]; exact (Finset.erase_subset _ _).trans (ih (by omega))
  exact this r le_rfl
open Classical in
noncomputable def uqerF (W : Finset C) : Finset C :=
  if h : ((Finset.univ : Finset C).filter (fun c => E.IsUQViolator W c)).Nonempty then
    W.erase (Classical.choose (Finset.exists_min_image _ (fun c => (E.supporters c).card) h))
  else W
open Classical in
lemma uqerF_step (W : Finset C) (hW : ¬ E.UQ W) : E.UQERStep W (uqerF E W) := by
  have hne : ((Finset.univ : Finset C).filter (fun c => E.IsUQViolator W c)).Nonempty := by
    unfold Election.UQ at hW; push Not at hW
    obtain ⟨c, hc⟩ := hW; exact ⟨c, by simp [hc]⟩
  obtain ⟨hmem, hmin⟩ := Classical.choose_spec
    (Finset.exists_min_image _ (fun c => (E.supporters c).card) hne)
  unfold uqerF
  rw [dif_pos hne]
  set p := Classical.choose (Finset.exists_min_image _ (fun c => (E.supporters c).card) hne)
    with hp
  exact ⟨p, by simpa using hmem, fun c' h => hmin c' (by simpa using h), rfl⟩
lemma uqer_run_exists : ∃ (Ws : ℕ → Finset C) (jstar : ℕ), E.IsUQERRun Ws jstar ∧
    E.k ≤ (Ws jstar).card := by
  classical
  obtain ⟨r, hr, hlt⟩ := iterate_until (uqerF E) (fun W => E.UQERStop W ∨ W.card < E.k)
    (fun W => W.card) (by
      intro W hW
      push Not at hW
      obtain ⟨hstop, -⟩ := hW
      have hUQ : ¬ E.UQ W := fun h => hstop (Or.inr h)
      obtain ⟨c, hc, -, heq⟩ := uqerF_step E W hUQ
      rw [heq]
      exact Finset.card_erase_lt_of_mem hc.1) Finset.univ
  have hcardk : ∀ j ≤ r, E.k ≤ ((uqerF E)^[j] Finset.univ).card := by
    intro j hj
    induction j with
    | zero => simpa using E.k_le_card
    | succ j ih =>
      have ih := ih (by omega)
      have h := hlt j (by omega)
      push Not at h
      obtain ⟨hstop, -⟩ := h
      have hne : ((uqerF E)^[j] Finset.univ).card ≠ E.k := fun h' => hstop (Or.inl h')
      have hUQ : ¬ E.UQ ((uqerF E)^[j] Finset.univ) := fun h' => hstop (Or.inr h')
      obtain ⟨c, hc, -, heq⟩ := uqerF_step E _ hUQ
      rw [Function.iterate_succ_apply', heq, Finset.card_erase_of_mem hc.1]
      omega
  have hk := hcardk r le_rfl
  have hstop : E.UQERStop ((uqerF E)^[r] Finset.univ) := by
    rcases hr with h | h
    · exact h
    · omega
  refine ⟨fun j => (uqerF E)^[j] Finset.univ, r, ⟨by simp, fun j hj => ?_, hstop⟩, hk⟩
  have h := hlt j hj
  push Not at h
  refine ⟨h.1, ?_⟩
  show E.UQERStep ((uqerF E)^[j] Finset.univ) ((uqerF E)^[j + 1] Finset.univ)
  rw [Function.iterate_succ_apply']
  exact uqerF_step E _ (fun h' => h.1 (Or.inr h'))
end R20
end BLQ_C20
open BLQ_C20 BLQ_C20.R20
theorem solution {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (E : Election V C) :
    (∃ W : Finset C, E.EJRPlus W ∧ E.UQ W ∧ W.card ≤ E.k) ∧
      ((∃ W : Finset C, E.EJRPlus W ∧ E.JUQ W ∧ W.card = E.k) ∨
        (∃ W : Finset C, E.EJRPlus W ∧ E.UQ W ∧ E.k ≤ W.card)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨W₀, hW₀⟩ := gjcr_exists E
    obtain ⟨Gs, r, hG0, hGstep, hGE, hW₀eq⟩ := hW₀
    have hcard0 : W₀.card ≤ E.k := by rw [hW₀eq]; exact gjcr_card_le E Gs r hG0 hGstep
    obtain ⟨Ps, r', hP0, hPstep, hPend⟩ := per_exists E W₀
    have hout : E.PEROutcome (Ps r') :=
      ⟨W₀, ⟨Gs, r, hG0, hGstep, hGE, hW₀eq⟩, Ps, r', hP0, hPstep, hPend, rfl⟩
    obtain ⟨hUQ, -, hEJR⟩ := BeyondLowerQuota.proposition_19_proportional_elimination E _ hout
    refine ⟨Ps r', hEJR, hUQ, ?_⟩
    have := per_subset E Ps r' hPstep
    rw [hP0] at this
    exact (Finset.card_le_card this).trans hcard0
  · obtain ⟨Ws, jstar, hrun, hk⟩ := uqer_run_exists E
    have hJUQ := BeyondLowerQuota.lemma_9_uqer_juq_invariant E Ws jstar hrun jstar le_rfl
    have hEJR := BeyondLowerQuota.lemma_10_uqer_ejr_plus_invariant E Ws jstar hrun jstar le_rfl
    rcases hrun.2.2 with hc | hUQ
    · exact Or.inl ⟨Ws jstar, hEJR, hJUQ, hc⟩
    · exact Or.inr ⟨Ws jstar, hEJR, hUQ, hk⟩
