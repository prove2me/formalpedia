-- Prove2me | solution 1 for PosNegVotes.theorem_1_phragmen_pjr_propdegree
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:22:56.396969+00:00
-- url     : https://prove2.me/submissions/0e3bb4e1-95d7-4a5b-89ce-3fcf5d3bd6c0

import Mathlib
import Definitions.hex_e4.hex_73.Def_PosNegVotes_Phragmen
import Definitions.hex_04.hex_03.Def_PosNegVotes_SymmetricUtility

set_option maxHeartbeats 1500000
open PosNegVotes Finset

variable {V C I : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] [DecidableEq I]

private lemma boughtSucc (x : ℕ → I) (j : ℕ) : bought x (j+1) = insert (x j) (bought x j) := by
  simp [bought,range_add_one]

private lemma boughtMono (x : ℕ → I) {a b : ℕ} (h : a ≤ b) : bought x a ⊆ bought x b :=
  image_subset_image (range_mono h)

private lemma prevSucc (t : ℕ → ℝ) (j : ℕ) : prevTime t (j+1) = t j := by simp [prevTime]

private lemma prevLe (t : ℕ → ℝ) (r : ℕ) (ht : ∀ j < r, prevTime t j ≤ t j)
    {a b : ℕ} (h : a ≤ b) (h' : b ≤ r) : prevTime t a ≤ prevTime t b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [prevSucc]; exact (ih (by omega)).trans (ht j h')

private lemma resetStep (H : I → Finset V) (x : ℕ → I) (t : ℕ → ℝ) (r : ℕ)
    (ht : ∀ j < r, prevTime t j ≤ t j) (i : V) (j : ℕ) (hj : j ≤ r) :
    0 ≤ lastReset H x t i j ∧ lastReset H x t i j ≤ prevTime t j ∧
    (j < r → lastReset H x t i (j+1) = if i ∈ H (x j) then t j else lastReset H x t i j) := by
  have aux (a : ℕ) (ha : a < r) (h : lastReset H x t i a ≤ prevTime t a) :
      lastReset H x t i (a+1) = if i ∈ H (x a) then t a else lastReset H x t i a := by
    have h' := h.trans (ht a ha)
    unfold lastReset at h' ⊢
    rw [range_add_one, filter_insert]
    split
    · rw [fold_insert_idem,max_eq_left h']
    · rfl
  suffices h : 0 ≤ lastReset H x t i j ∧ lastReset H x t i j ≤ prevTime t j from
    ⟨h.1,h.2,fun hj' => aux j hj' h.2⟩
  induction j with
  | zero => simp [lastReset,prevTime]
  | succ j ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    rw [aux j hj h₂,prevSucc]
    split
    · exact ⟨h₁.trans (h₂.trans (ht j hj)),le_rfl⟩
    · exact ⟨h₁,h₂.trans (ht j hj)⟩

private lemma horizon (H : I → Finset V) (price : I → ℝ) (income : ℝ → ℝ)
    (avail : Finset I → I → Prop) (r : ℕ) (x : ℕ → I) (t : ℕ → ℝ)
    (hr : IsPurchaseRun H price income avail r x t) (T : ℝ) (hT : 0 ≤ T) :
    ∃ p ≤ r, prevTime t p ≤ T ∧ ∀ y, avail (bought x p) y → money H income x t y T p < price y := by
  let F := (range (r+1)).filter (fun j => prevTime t j ≤ T)
  have hF : F.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa [prevTime] using hT⟩⟩
  let p := F.max' hF
  have hp : p ∈ F := max'_mem _ _
  obtain ⟨hp',hpt⟩ := mem_filter.mp hp
  have hp'' := mem_range.mp hp'
  refine ⟨p,by omega,hpt,?_⟩
  intro y hy
  rcases eq_or_lt_of_le (show p ≤ r by omega) with h | h
  · rw [h] at hy hpt ⊢; exact hr.2.2.2.2 _ hy T hpt
  · have hlt : T < t p := by
      by_contra! hle
      have hs : p+1 ∈ F := mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [prevSucc]; exact hle⟩
      have h' : p+1 ≤ p := le_max' _ _ hs
      omega
    exact (hr.2.2.2.1 p h _ hy).2 T hpt hlt

private noncomputable def paid (H : I → Finset V) (x : ℕ → I) (t : ℕ → ℝ) (j : ℕ) (S : Finset V) :=
  ∑ i ∈ S, lastReset H x t i j

private lemma paidStep (H : I → Finset V) (x : ℕ → I) (t : ℕ → ℝ) (r : ℕ)
    (ht : ∀ j < r, prevTime t j ≤ t j) (S : Finset V) (j : ℕ) (hj : j < r) :
    paid H x t (j+1) S - paid H x t j S =
      ∑ i ∈ S ∩ H (x j), (t j - lastReset H x t i j) := by
  have he : S ∩ H (x j) = S.filter (· ∈ H (x j)) := by ext; simp
  rw [paid, paid, ← sum_sub_distrib, he, sum_filter]
  apply sum_congr rfl
  intro i _
  rw [(resetStep H x t r ht i j hj.le).2.2 hj]
  split <;> simp

private lemma paidBounds (H : I → Finset V) (x : ℕ → I) (t : ℕ → ℝ) (r : ℕ)
    (ht : ∀ j < r, prevTime t j ≤ t j) (S : Finset V) (j : ℕ) (hj : j ≤ r)
    (τ : ℝ) (hτ : prevTime t j ≤ τ) : 0 ≤ paid H x t j S ∧ paid H x t j S ≤ S.card * τ := by
  constructor
  · exact sum_nonneg (fun i _ => (resetStep H x t r ht i j hj).1)
  · calc
      _ ≤ ∑ _i ∈ S, τ := sum_le_sum (fun i _ => (resetStep H x t r ht i j hj).2.1.trans hτ)
      _ = _ := by simp

private noncomputable def potential (H : I → Finset V) (x : ℕ → I) (t : ℕ → ℝ)
    (S : Finset V) (j : ℕ) (τ : ℝ) :=
  ∑ i ∈ S, ((S.card : ℝ)*(τ - lastReset H x t i j) - 2)^2

private lemma potDrift (H : I → Finset V) (x : ℕ → I) (t : ℕ → ℝ)
    (S : Finset V) (j : ℕ) (a b : ℝ) (hab : a ≤ b) (hp : 0 ≤ paid H x t j S)
    (hb : S.card * b - paid H x t j S ≤ 1) :
    potential H x t S j b - potential H x t S j a ≤
       -2 * (S.card : ℝ)^2 * (b-a) + S.card *
        ((max (1-S.card*b) 0)^2 - (max (1-S.card*a) 0)^2) := by
  let s : ℝ := S.card
  have hs : 0 ≤ s := by positivity
  let U := paid H x t j S
  have hEq : potential H x t S j b - potential H x t S j a =
      s*(b-a) * (s*(s*a+s*b-4)-2*s*U) := by
    unfold potential
    rw [← sum_sub_distrib]
    calc
      _ = ∑ i ∈ S, (s*(b-a)*(s*a+s*b-4) - 2*s^2*(b-a)*lastReset H x t i j) := by
        apply sum_congr rfl; intro i _; unfold s; ring
      _ = _ := by rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]; unfold U paid s; ring
  rw [hEq]
  have haux : s*(b-a)*(s*a+s*b-2*U-2) ≤ (max (1-s*b) 0)^2 - (max (1-s*a) 0)^2 := by
    have hd : s*a ≤ s*b := mul_le_mul_of_nonneg_left hab hs
    have hp' : 0 ≤ U := hp
    have hb' : s*b-U ≤ 1 := hb
    have hδ : 0 ≤ s*(b-a) := mul_nonneg hs (sub_nonneg.mpr hab)
    rcases le_total (s*b) 1 with h | h
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      linarith [mul_nonneg hδ hp']
    rw [max_eq_right (by linarith)]
    rcases le_total (s*a) 1 with h' | h'
    · rw [max_eq_left (by linarith)]
      have h₁ := mul_le_mul_of_nonneg_left (show s*a+s*b-2*U-2 ≤ s*a-1 by linarith) hδ
      have h₂ := mul_le_mul_of_nonpos_right (show 1-s*a ≤ s*(b-a) by linarith) (show s*a-1 ≤ 0 by linarith)
      linarith
    · rw [max_eq_right (by linarith)]
      linarith [mul_nonpos_of_nonneg_of_nonpos hδ (show s*a+s*b-2*U-2 ≤ 0 by linarith)]
  have h := mul_le_mul_of_nonneg_left haux hs
  unfold s at *; linarith only [h]

private lemma potReset (H : I → Finset V) (x : ℕ → I) (t : ℕ → ℝ) (r : ℕ)
    (ht : ∀ j < r, prevTime t j ≤ t j) (S : Finset V) (j : ℕ) (hj : j < r) :
    potential H x t S (j+1) (t j) - potential H x t S j (t j) ≤
      ∑ i ∈ S, if i ∈ H (x j) then (4 : ℝ) else 0 := by
  rw [potential,potential,← sum_sub_distrib]
  apply sum_le_sum; intro i _
  rw [(resetStep H x t r ht i j hj.le).2.2 hj]
  split
  · simp only [sub_self,mul_zero]; nlinarith [sq_nonneg ((S.card : ℝ)*(t j-lastReset H x t i j)-2)]
  · simp

private lemma memBallot (E : Election V C) (i : V) (y : C ⊕ C) :
    i ∈ E.posNegHolders y ↔ y ∈ E.ballotItems i := by
  cases y <;> simp [Election.posNegHolders,Election.approvers,Election.disapprovers,Election.ballotItems]

private lemma newItem (E : Election V C) (B : Finset (C ⊕ C)) (y : C ⊕ C) (hy : E.phragmenAvail B y) :
    y ∉ B ∧ y.swap ∉ B := by
  cases y <;> simp [Election.phragmenAvail] at hy ⊢ <;> tauto

private lemma paidCount (E : Election V C) (r : ℕ) (x : ℕ → C ⊕ C) (t : ℕ → ℝ)
    (hr : IsPurchaseRun E.posNegHolders (fun _ => 1) id E.phragmenAvail r x t)
    (S : Finset V) (G : Finset (C ⊕ C)) (hG : ∀ y, ∀ i ∈ S, i ∈ E.posNegHolders y → y ∈ G)
    (j : ℕ) (hj : j ≤ r) :
    paid E.posNegHolders x t j univ = (bought x j).card ∧
    paid E.posNegHolders x t j S ≤ ((bought x j ∩ G).card : ℝ) ∧
    ((bought x j \ G).card : ℝ) ≤ Sᶜ.card * prevTime t j := by
  let H := E.posNegHolders
  suffices h : paid H x t j univ = (bought x j).card ∧ paid H x t j S ≤ ((bought x j ∩ G).card : ℝ) by
    refine ⟨h.1,h.2,?_⟩
    have hp : paid H x t j S + paid H x t j Sᶜ = paid H x t j univ := sum_add_sum_compl S _
    have hc := card_sdiff_add_card_inter (bought x j) G
    have hc' : ((bought x j \ G).card : ℝ) + (bought x j ∩ G).card = (bought x j).card := by exact_mod_cast hc
    linarith [h.1,h.2,(paidBounds H x t r hr.1 Sᶜ j hj _ le_rfl).2]
  induction j with
  | zero => simp [paid,bought,lastReset]
  | succ j ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    have hv := newItem E _ _ (hr.2.1 j hj)
    have hp : ∑ i ∈ H (x j), (t j - lastReset H x t i j) = 1 := hr.2.2.1 j hj
    have hs := paidStep H x t r hr.1 S j hj
    rw [boughtSucc]
    constructor
    · have he := paidStep H x t r hr.1 univ j hj
      rw [univ_inter,hp] at he
      rw [card_insert_of_notMem hv.1, Nat.cast_add,Nat.cast_one]; linarith
    · by_cases h : x j ∈ G
      · have hle : (∑ i ∈ S ∩ H (x j), (t j - lastReset H x t i j)) ≤ 1 := by
          rw [← hp]
          apply sum_le_sum_of_subset_of_nonneg inter_subset_right
          intro i _ _
          exact sub_nonneg.mpr (((resetStep H x t r hr.1 i j (by omega)).2.1).trans (hr.1 j hj))
        rw [show insert (x j) (bought x j) ∩ G = insert (x j) (bought x j ∩ G) by ext; simp; grind,
          card_insert_of_notMem (by simp [hv.1]), Nat.cast_add,Nat.cast_one]; linarith
      · have hnil : S ∩ H (x j) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro i hi; exact h (hG _ _ (mem_inter.mp hi).1 (mem_inter.mp hi).2)
        rw [hnil,sum_empty] at hs
        rw [show insert (x j) (bought x j) ∩ G = bought x j ∩ G by ext; simp; grind]; linarith

private lemma boughtComplete (E : Election V C) (r : ℕ) (x : ℕ → C ⊕ C)
    (ha : ∀ j < r, E.phragmenAvail (bought x j) (x j)) : bought x r ⊆ completeOutcome (bought x r).toLeft := by
  have h : ∀ j ≤ r, ∀ y ∈ bought x j, y.swap ∉ bought x j := by
    intro j hj
    induction j with
    | zero => simp [bought]
    | succ j ih =>
      have hn := (newItem E _ _ (ha j hj)).2
      rw [boughtSucc]
      intro y hy h'
      rcases mem_insert.mp hy with rfl | hy
      · rcases mem_insert.mp h' with hs | hs
        · generalize x j = z at hs; cases z <;> simp at hs
        · exact hn hs
      · rcases mem_insert.mp h' with hs | hs
        · rw [← hs,Sum.swap_swap] at hn; exact hn hy
        · exact ih (by omega) y hy hs
  intro y hy
  cases y with
  | inl c => exact inl_mem_disjSum.mpr (mem_toLeft.mpr hy)
  | inr c => exact inr_mem_disjSum.mpr (mem_compl.mpr fun hm => h r le_rfl _ hy (mem_toLeft.mp hm))

private lemma satisfaction (E : Election V C) (r : ℕ) (x : ℕ → C ⊕ C) (t : ℕ → ℝ)
    (hr : IsPurchaseRun E.posNegHolders (fun _ => 1) id E.phragmenAvail r x t)
    (S : Finset V) (p : ℕ) (hp : p ≤ r) (ℓ T : ℝ) (hℓ : 1 ≤ ℓ)
    (hT : (S.card : ℝ) * T = ℓ) (hpt : prevTime t p ≤ T)
    (hcash : ∀ j < p, (S.card : ℝ) * t j - paid E.posNegHolders x t j S ≤ 1)
    (hend : (S.card : ℝ) * T - paid E.posNegHolders x t p S ≤ 1) :
    (ℓ-1)/2 * S.card ≤ ∑ i ∈ S, (E.utility i (bought x r).toLeft : ℝ) := by
  let H := E.posNegHolders
  let s := (S.card : ℝ)
  let count := fun j => ∑ i ∈ S, ((E.ballotItems i ∩ bought x j).card : ℝ)
  let bound := fun j τ => 3*s + s*(max (1-s*τ) 0)^2 - 2*s^2*τ + 4*count j
  have extend (j : ℕ) (hj : j ≤ p) (τ : ℝ) (ha : prevTime t j ≤ τ)
      (hb : s*τ - paid H x t j S ≤ 1)
      (h : potential H x t S j (prevTime t j) ≤ bound j (prevTime t j)) :
      potential H x t S j τ ≤ bound j τ := by
    have hd := potDrift H x t S j (prevTime t j) τ ha
      (paidBounds H x t r hr.1 S j (hj.trans hp) τ ha).1 hb
    unfold bound s at h ⊢
    linarith only [h,hd]
  have inv (j : ℕ) (hj : j ≤ p) : potential H x t S j (prevTime t j) ≤ bound j (prevTime t j) := by
    induction j with
    | zero =>
      simp [potential,prevTime,lastReset,bound,s,count,bought]; linarith
    | succ j ih =>
      have hj' : j < r := by omega
      have hn := (newItem E _ _ (hr.2.1 j hj')).1
      have he := extend j (by omega) (t j) (hr.1 j hj') (hcash j hj) (ih (by omega))
      have hdiff : (∑ i ∈ S, if i ∈ H (x j) then (4 : ℝ) else 0) = 4*(count (j+1) - count j) := by
        unfold count; rw [← sum_sub_distrib,mul_sum]
        apply sum_congr rfl; intro i _
        simp only [boughtSucc,H,memBallot]
        by_cases h : x j ∈ E.ballotItems i
        · rw [if_pos h,show E.ballotItems i ∩ insert (x j) (bought x j) =
              insert (x j) (E.ballotItems i ∩ bought x j) by ext; simp; grind,
            card_insert_of_notMem (by simp [hn])]; push_cast; ring
        · rw [if_neg h,show E.ballotItems i ∩ insert (x j) (bought x j) =
              E.ballotItems i ∩ bought x j by ext; simp; grind]; ring
      have hrst := potReset H x t r hr.1 S j hj'
      rw [hdiff] at hrst
      rw [prevSucc]; unfold bound at he ⊢; linarith only [he,hrst]
  have high := extend p le_rfl T hpt hend (inv p le_rfl)
  unfold bound s at high
  rw [hT, max_eq_right (by linarith : 1-ℓ ≤ 0)] at high
  have low : (S.card : ℝ) ≤ potential H x t S p T := by
    have h : (∑ i ∈ S, (3 - 2 * S.card * (T - lastReset H x t i p))) ≤ potential H x t S p T := by
      apply sum_le_sum
      intro i _
      nlinarith [sq_nonneg ((S.card : ℝ)*(T-lastReset H x t i p)-1)]
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at h
    change (S.card : ℝ)*3 - 2*S.card*(S.card*T-paid H x t p S) ≤ _ at h
    have hend' : (S.card : ℝ)*T-paid H x t p S ≤ 1 := hend
    linarith [mul_le_mul_of_nonneg_left hend' (Nat.cast_nonneg (α := ℝ) S.card)]
  have hct : count p ≤ ∑ i ∈ S, (E.utility i (bought x r).toLeft : ℝ) := by
    apply sum_le_sum; intro i _
    exact_mod_cast card_le_card (inter_subset_inter (Subset.refl (E.ballotItems i))
      ((boughtMono x hp).trans (boughtComplete E r x hr.2.1)))
  linarith only [hct,low,high,congrArg (fun v : ℝ => S.card * v) hT]

private lemma available (E : Election V C) (S : Finset V) (M G B : Finset (C ⊕ C))
    (hM : M = (E.commonApproved S).disjSum (E.commonDisapproved S))
    (hG : G = (S.biUnion E.A).disjSum (S.biUnion E.D))
    (hk : B.toLeft.card < E.k) (hc : (M ∩ B).card + (B \ G).card < M.card) :
    ∃ y ∈ M, E.phragmenAvail B y := by
  by_contra! h
  have sub : M ⊆ M ∩ B ∪ (B \ G).image Sum.swap := by
    intro y hy
    by_cases hb : y ∈ B
    · exact mem_union_left _ (mem_inter.mpr ⟨hy,hb⟩)
    refine mem_union_right _ (mem_image.mpr ⟨y.swap,mem_sdiff.mpr ⟨?_,?_⟩,Sum.swap_swap _⟩)
    · have hn := h y hy
      cases y <;> simp [Election.phragmenAvail,hb,hk] at hn ⊢ <;> tauto
    · rw [hM] at hy; rw [hG]
      cases y with
      | inl c =>
        intro h'; obtain ⟨i,hi,hd⟩ := mem_biUnion.mp (inr_mem_disjSum.mp h')
        exact disjoint_left.mp (E.disjoint_AD i) ((mem_filter.mp (inl_mem_disjSum.mp hy)).2 i hi) hd
      | inr c =>
        intro h'; obtain ⟨i,hi,ha⟩ := mem_biUnion.mp (inl_mem_disjSum.mp h')
        exact disjoint_left.mp (E.disjoint_AD i) ha ((mem_filter.mp (inr_mem_disjSum.mp hy)).2 i hi)
  have hh := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  omega

theorem solution {V C : Type*} [Fintype V] [Fintype C]
    [DecidableEq V] [DecidableEq C] (E : Election V C) (W : Finset C)
    (hW : E.IsPhragmenOutcome W) (S : Finset V) (ℓ : ℕ) (hS : E.IsStronglyCohesive S ℓ) :
    ℓ ≤ (((S.biUnion E.A).disjSum (S.biUnion E.D)) ∩ completeOutcome W).card ∧
      ((ℓ : ℝ) - 1) / 2 ≤ E.avgsat S W := by
  obtain ⟨r,x,t,hr,rfl⟩ := hW
  by_cases hl : ℓ = 0
  · subst ℓ; refine ⟨Nat.zero_le _, ?_⟩
    exact le_trans (by norm_num : ((0 : ℕ) - (1 : ℝ))/2 ≤ 0) (by unfold Election.avgsat; positivity)
  have hl' : (1 : ℝ) ≤ ℓ := by exact_mod_cast (show 1 ≤ ℓ by omega)
  let M := (E.commonApproved S).disjSum (E.commonDisapproved S)
  let G := (S.biUnion E.A).disjSum (S.biUnion E.D)
  let H := E.posNegHolders
  have hm : ℓ ≤ (S.card : ℝ) / Fintype.card V * (min E.k M.card : ℕ) := by
    unfold M; rw [card_disjSum]; exact hS
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast E.voters_nonempty
  have hs : (0 : ℝ) < S.card := by
    by_contra! hs
    have hz := le_antisymm hs (Nat.cast_nonneg _)
    rw [hz,zero_div,zero_mul] at hm; linarith
  let T := (ℓ : ℝ) / S.card
  have hT : 0 ≤ T := by unfold T; positivity
  have hst : (S.card : ℝ)*T = ℓ := by unfold T; field_simp
  have hnt : (Fintype.card V : ℝ) * T ≤ (min E.k M.card : ℕ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hn] at hm
    apply le_of_mul_le_mul_left _ hs
    linarith [congrArg (fun a : ℝ => a * Fintype.card V) hst]
  have hnM := hnt.trans (show ((min E.k M.card : ℕ) : ℝ) ≤ M.card by exact_mod_cast min_le_right _ _)
  have hnk := hnt.trans (show ((min E.k M.card : ℕ) : ℝ) ≤ E.k by exact_mod_cast min_le_left _ _)
  have hGi (y : C ⊕ C) (i : V) (hi : i ∈ S) (hy : i ∈ H y) : y ∈ G := by
    cases y with
    | inl c => exact inl_mem_disjSum.mpr (mem_biUnion.mpr ⟨i,hi,(mem_filter.mp hy).2⟩)
    | inr c => exact inr_mem_disjSum.mpr (mem_biUnion.mpr ⟨i,hi,(mem_filter.mp hy).2⟩)
  have hMi (y : C ⊕ C) (hy : y ∈ M) : S ⊆ H y := by
    intro i hi
    cases y with
    | inl c => exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (inl_mem_disjSum.mp hy)).2 i hi⟩
    | inr c => exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (inr_mem_disjSum.mp hy)).2 i hi⟩
  have hc := boughtComplete E r x hr.2.1
  by_cases hmany : ℓ ≤ (M ∩ bought x r).card
  · obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by exact_mod_cast hs)
    have hmg : M ⊆ G := fun y hy => hGi _ i hi (hMi _ hy hi)
    refine ⟨hmany.trans (card_le_card (inter_subset_inter hmg hc)), ?_⟩
    rw [Election.avgsat,le_div_iff₀ hs]
    calc
      _ ≤ ∑ _i ∈ S, (ℓ : ℝ) := by rw [sum_const,nsmul_eq_mul]; nlinarith
      _ ≤ _ := by
        apply sum_le_sum; intro v hv
        have hm' : M ⊆ E.ballotItems v := fun y hy => (memBallot E v y).mp (hMi _ hy hv)
        exact_mod_cast hmany.trans (card_le_card (inter_subset_inter hm' hc))
  have avail (j : ℕ) (hj : j ≤ r) (ht : prevTime t j ≤ T) (hk : (bought x j).toLeft.card < E.k) :
      ∃ y ∈ M, E.phragmenAvail (bought x j) y := by
    apply available E S M G _ rfl rfl hk
    have hb := (paidCount E r x t hr S G hGi j hj).2.2
    have hb' := hb.trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) Sᶜ.card))
    rw [card_compl,Nat.cast_sub S.card_le_univ] at hb'
    have hlt : ((M ∩ bought x j).card : ℝ) < ℓ := by
      exact_mod_cast lt_of_le_of_lt (card_le_card (inter_subset_inter (Subset.refl M) (boughtMono x hj)))
        (lt_of_not_ge hmany)
    have : ((M ∩ bought x j).card : ℝ) + (bought x j \ G).card < M.card := by linarith
    exact_mod_cast this
  have hmoney (j : ℕ) (hj : j ≤ r) (τ : ℝ) (ht : prevTime t j ≤ τ) (y : C ⊕ C) (hy : y ∈ M) :
      (S.card : ℝ)*τ - paid H x t j S ≤ money H id x t y τ j := by
    have he : (S.card : ℝ)*τ = ∑ _i ∈ S, τ := by simp
    rw [he,paid,← sum_sub_distrib]; apply sum_le_sum_of_subset_of_nonneg (hMi y hy)
    intro i _ _; exact sub_nonneg.mpr ((resetStep H x t r hr.1 i j hj).2.1.trans ht)
  obtain ⟨p,hp,hpt,hstop⟩ := horizon _ _ _ _ _ _ _ hr T hT
  have hend : (S.card : ℝ)*T - paid H x t p S < 1 := by
    by_cases hk : (bought x p).toLeft.card < E.k
    · obtain ⟨y,hy,ha⟩ := avail p hp hpt hk
      exact (hmoney p hp T hpt y hy).trans_lt (hstop y ha)
    · have hct : (E.k : ℝ) ≤ (bought x p).card := by
        exact_mod_cast (le_of_not_gt hk).trans card_toLeft_le
      have hpd : paid H x t p univ = (bought x p).card := (paidCount E r x t hr S G hGi p hp).1
      have hb := (paidBounds H x t r hr.1 Sᶜ p hp T hpt).2
      rw [card_compl,Nat.cast_sub S.card_le_univ] at hb
      have hspl : paid H x t p S + paid H x t p Sᶜ = paid H x t p univ := sum_add_sum_compl S _
      linarith
  constructor
  · have hpay : paid H x t p S ≤ ((bought x p ∩ G).card : ℝ) := (paidCount E r x t hr S G hGi p hp).2.1
    have hlt : (ℓ : ℝ) < (bought x p ∩ G).card + (1 : ℝ) := by linarith
    have hh : ℓ < (bought x p ∩ G).card + 1 := by exact_mod_cast hlt
    rw [inter_comm] at hh
    exact (Nat.le_of_lt_succ hh).trans (card_le_card (inter_subset_inter (Subset.refl G) ((boughtMono x hp).trans hc)))
  · rw [Election.avgsat,le_div_iff₀ hs]
    apply satisfaction E r x t hr S p hp ℓ T hl' hst hpt _ hend.le
    intro j hj
    have hjr : j < r := by omega
    have hjt := (prevLe t r hr.1 (show j ≤ p by omega) hp).trans hpt
    obtain ⟨y,hy,ha⟩ := avail j hjr.le hjt (hr.2.1 j hjr).2.2
    exact (hmoney j hjr.le _ (hr.1 j hjr) y hy).trans (hr.2.2.2.1 _ hjr _ ha).1
