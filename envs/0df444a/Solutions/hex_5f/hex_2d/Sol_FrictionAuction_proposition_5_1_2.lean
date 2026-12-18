-- Prove2me | solution 2 for FrictionAuction.proposition_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:24:49.18583+00:00
-- url     : https://prove2.me/submissions/eb7ebcfc-97bb-4e53-aa3f-29323a9208d2

import Theorems.hex_b4.hex_6b.Thm_FrictionAuction_proposition_3_6
import Theorems.hex_0a.hex_fc.Thm_FrictionAuction_active_requirement_after_perturbation
import Definitions.hex_fb.hex_2f.Def_FrictionAuction_Algorithm1
open FrictionAuction Finset
private lemma req_spec {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (i : N) (S : Finset M) :
    (∃ x ∈ demand mk i p, req mk i S p = setSum x S) ∧
      ∀ x ∈ demand mk i p, req mk i S p ≤ setSum x S := by
  classical
  have hb (x : M → ℤ) : x ∈ boxFin mk.s ↔ x ∈ box mk.s := by simp [boxFin,FrictionAuction.box,Fintype.mem_piFinset]
  have h0 : (boxFin mk.s).Nonempty := ⟨0,(hb _).2 fun j => ⟨le_rfl,mk.s_nonneg j⟩⟩
  obtain ⟨x,hx,hm⟩ := (boxFin mk.s).exists_max_image (fun x => utility mk i x p) h0
  have hx' : x ∈ demand mk i p := ⟨(hb _).1 hx, fun y hy => hm y ((hb _).2 hy)⟩
  let F := (boxFin mk.s).filter (fun x => x ∈ demand mk i p)
  have hF (y) : y ∈ F ↔ y ∈ demand mk i p := by
    simp only [F,mem_filter,hb,and_iff_right_iff_imp]
    exact fun h => h.1
  have hn : F.Nonempty := ⟨x,(hF _).2 hx'⟩
  have he : req mk i S p = F.inf' hn (fun y => setSum y S) := dif_pos hn
  rw [he]
  obtain ⟨y,hy,hy'⟩ := F.exists_mem_eq_inf' hn (fun y => setSum y S)
  exact ⟨⟨y,(hF _).1 hy,hy'⟩,fun z hz => F.inf'_le _ ((hF _).2 hz)⟩

private lemma supermod {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (hp : ∀ j, 0 ≤ p j) (A B : Finset M) :
    overDemand mk A p + overDemand mk B p ≤ overDemand mk (A ∩ B) p + overDemand mk (A ∪ B) p := by
  classical
  let d : M → ℝ := fun j => if j ∈ A ∩ B then 1 else 0
  have hd j : 0 ≤ d j := by simp [d]; split <;> norm_num
  have supp : posSupp d = A ∩ B := by ext j; by_cases ha : j ∈ A <;> by_cases hb : j ∈ B <;> simp [ha,hb,d,posSupp]
  obtain ⟨δ,hδ,H⟩ := active_requirement_after_perturbation mk p d hp hd
  let e := δ/2
  have he : 0 < e := half_pos hδ
  have hsmall := H e he (half_lt_self hδ)
  rw [supp] at hsmall
  have hle : p ≤ p + e • d := fun j => le_add_of_nonneg_right (mul_nonneg he.le (hd j))
  have modular (x : M → ℤ) : setSum x (A ∩ B) + setSum x (A ∪ B) = setSum x A + setSum x B := by
    unfold setSum
    rw [add_comm, sum_union_inter]
  have each (i : N) : req mk i A p + req mk i B p ≤ req mk i (A ∩ B) p + req mk i (A ∪ B) p := by
    let Y := univ \ (A ∪ B)
    have hag j (hj : j ∈ Y) : p j = (p + e • d) j := by
      have h : j ∉ A ∩ B := fun h => (mem_sdiff.mp hj).2 (mem_union_left _ (mem_inter.mp h).1)
      change p j = p j + e * (if j ∈ A ∩ B then 1 else 0)
      rw [if_neg h, mul_zero, add_zero]
    have hc := (proposition_3_6 mk p _ hp hle Y hag i).2.1.2
    have hY : univ \ Y = A ∪ B := by ext; simp [Y]
    rw [hY] at hc
    obtain ⟨x,hx,hit⟩ := (req_spec mk (p + e • d) i (A ∪ B)).1
    obtain ⟨hx0,hI⟩ := hsmall i x hx
    have hA := (req_spec mk p i A).2 x hx0
    have hB := (req_spec mk p i B).2 x hx0
    linarith [modular x]
  unfold overDemand
  linarith [modular mk.s, show (∑ i, req mk i A p) + (∑ i, req mk i B p) ≤
      (∑ i, req mk i (A ∩ B) p) + ∑ i, req mk i (A ∪ B) p by
      simpa [sum_add_distrib] using sum_le_sum (s := univ) (fun i _ => each i)]

private lemma leastExists {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (hp : 0 ≤ p) : ∃ X, IsMinMaxOverDemanded mk p X := by
  classical
  let f := fun A => overDemand mk A p
  obtain ⟨A,_,hA⟩ := univ.exists_max_image f univ_nonempty
  let F := univ.filter (fun B => f B = f A)
  have hF (B) : B ∈ F ↔ f B = f A := by simp [F]
  obtain ⟨S,hS,hmin⟩ := F.exists_min_image card ⟨A,(hF _).2 rfl⟩
  have hmax B : f B ≤ f S := ((hF _).1 hS) ▸ hA B (mem_univ _)
  have hXs : IsMinMaxOverDemanded mk p S := by
    refine ⟨hmax,fun B hB => ?_⟩
    have h := supermod mk p hp S B
    change f S + f B ≤ f (S ∩ B) + f (S ∪ B) at h
    have eq : f (S ∩ B) = f S := by linarith [hmax (S ∪ B),hmax (S ∩ B), show f S ≤ f B from hB S]
    have hc := hmin (S ∩ B) ((hF _).2 (eq.trans ((hF _).1 hS)))
    exact (Finset.eq_of_subset_of_card_le inter_subset_left hc) ▸ (inter_subset_right (s₁ := S) (s₂ := B))
  exact ⟨S,hXs⟩

open Filter Topology
private lemma approach {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p d : M → ℝ) (hp : 0 ≤ p) (hd : 0 ≤ d) (c : ℝ) (hc : 0 < c) :
    ∃ r : ℝ, 0 ≤ r ∧ r < c ∧ ∀ i : N, demand mk i (p + r • d) ⊆ demand mk i (p + c • d) := by
  classical
  let P := fun e : ℝ => p + (max e 0) • d
  have hP (e : ℝ) (j : M) : 0 ≤ P e j := add_nonneg (hp j) (mul_nonneg (le_max_right ..) (hd j))
  have hcont (i : N) (x : M → ℤ) : Continuous (fun e => utility mk i x (P e)) := by
    apply continuous_const.sub
    apply continuous_finsetSum
    intro j _
    apply Continuous.mul _ continuous_const
    apply (mk.q_cont i j).comp_continuous
    · change Continuous (fun e : ℝ => p j + max e 0 * d j)
      fun_prop
    · exact fun e => hP e j
  have keep (i : N) (x : M → ℤ) : ∀ᶠ e in 𝓝 c, x ∈ demand mk i (P e) → x ∈ demand mk i (P c) := by
    by_cases hx : x ∈ demand mk i (P c)
    · exact Eventually.of_forall fun _ _ => hx
    by_cases hb : x ∈ FrictionAuction.box mk.s
    · obtain ⟨y, hy, hlt⟩ : ∃ y ∈ FrictionAuction.box mk.s, utility mk i x (P c) < utility mk i y (P c) := by
        by_contra! h
        exact hx ⟨hb,h⟩
      filter_upwards [(hcont i x).continuousAt.eventually_lt (hcont i y).continuousAt hlt] with e he hx'
      exact (he.not_ge (hx'.2 y hy)).elim
    · exact Eventually.of_forall fun _ h => (hb h.1).elim
  have hall : ∀ᶠ e in 𝓝 c, ∀ i : N, ∀ x ∈ boxFin mk.s,
      x ∈ demand mk i (P e) → x ∈ demand mk i (P c) :=
    eventually_all.mpr fun i => (eventually_all_finset _).mpr fun x _ => keep i x
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hall
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hc hδ)
  let r := c-b
  have hr : 0 ≤ r := sub_nonneg.mpr (hb'.le.trans (min_le_left ..))
  have hr' : r < c := sub_lt_self _ hb
  have hin : r ∈ Metric.ball c δ := by
    simp [r,Real.dist_eq,abs_of_pos hb,hb'.trans_le (min_le_right ..)]
  refine ⟨r,hr,hr',fun i x hx => ?_⟩
  have hm : x ∈ boxFin mk.s := by simpa [boxFin,Fintype.mem_piFinset,FrictionAuction.box] using hx.1
  simpa [P,max_eq_left hc.le] using hball hin i x hm (by simpa [P,max_eq_left hr] using hx)

private lemma compareEnd {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p d q : M → ℝ) (hp : 0 ≤ p) (it : IsIteration mk p d q) (Y : Finset M)
    (hY : IsMinMaxOverDemanded mk q Y) :
    overDemand mk Y q ≤ overDemand mk (posSupp d) p ∧
      (overDemand mk Y q = overDemand mk (posSupp d) p → posSupp d ⊆ Y) := by
  classical
  obtain ⟨hl,_,c,hc,rfl⟩ := it
  obtain ⟨δ,hδ,H⟩ := hl.2
  have hδc : δ ≤ c := hc.1 ⟨hδ.le,H⟩
  obtain ⟨r,hr,hr',hinc⟩ := approach mk p d hp hl.1 c (hδ.trans_le hδc)
  obtain ⟨lam,hlam,hrlam,_⟩ := hc.exists_between hr'
  have hX := hlam.2 r hr hrlam
  let u := p + r • d
  have hru : p ≤ u := fun j => le_add_of_nonneg_right (mul_nonneg hr (hl.1 j))
  have dec : overDemand mk (posSupp d) u ≤ overDemand mk (posSupp d) p := by
    apply sub_le_sub_right
    apply sum_le_sum
    intro i _
    let C := univ \ posSupp d
    have heq j (hj : j ∈ C) : p j = u j := by
      have hn := (mem_sdiff.mp hj).2
      have h0 : d j = 0 := le_antisymm (not_lt.mp (fun h => hn (mem_filter.mpr ⟨mem_univ _,h⟩))) (hl.1 j)
      simp [u,h0]
    simpa [C] using (proposition_3_6 mk p u hp hru C heq i).2.1.2
  have hreq : overDemand mk Y (p + c • d) ≤ overDemand mk Y u := by
    apply sub_le_sub_right
    apply sum_le_sum
    intro i _
    obtain ⟨x,hx,hit⟩ := (req_spec mk u i Y).1
    rw [hit]; exact (req_spec mk _ i Y).2 x (hinc i hx)
  have hm := hX.1 Y
  exact ⟨hreq.trans (hm.trans dec),fun he => hX.2 Y (fun B =>
    (hX.1 B).trans (dec.trans (he ▸ hreq)))⟩

private lemma count_step (m a b x y k base : ℤ) (v : Prop) [Decidable v]
    (hm : 0 ≤ m+1) (hn : b ≤ a) (hx : x ≤ m) (hy : 0 ≤ y)
    (same : b = a → x ≤ y) (event : b = a → v → x < y)
    (prev : (m+1)*a-x+k ≤ base) :
    (m+1)*b-y+(k+if v then 1 else 0) ≤ base := by
  by_cases eq : b = a
  · subst b
    by_cases hv : v
    · simp only [if_pos hv]; linarith [event rfl hv]
    · simp only [if_neg hv]; linarith [same rfl]
  · have h : b+1 ≤ a := by omega
    have hprod := mul_le_mul_of_nonneg_left h hm
    by_cases hv : v <;> simp [hv] <;> linarith

open Classical in
theorem solution {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (T : ℕ) (P D : ℕ → M → ℝ) (hrun : IsPartialRun mk T P D) :
    (((Finset.range T).filter (fun t => EndsWithEventA mk P D t)).card : ℤ) ≤
      (∑ j, mk.s j) * ((Fintype.card M : ℤ) + 1) * (Fintype.card N : ℤ) := by
  classical
  have hpos (t : ℕ) (ht : t ≤ T) : 0 ≤ P t := by
    induction t with
    | zero => simp [hrun.1]
    | succ t ih =>
      obtain ⟨hs,_,c,hc,hp⟩ := hrun.2 t (by omega)
      have h0 : 0 ≤ c := hc.1 ⟨le_rfl,fun _ a b => (b.not_ge a).elim⟩
      rw [hp]
      exact fun j => add_nonneg (ih (by omega) j) (mul_nonneg h0 (hs.1 j))
  let X := fun t => if h : t ≤ T then (leastExists mk (P t) (hpos t h)).choose else ∅
  have spec t (ht : t ≤ T) : IsMinMaxOverDemanded mk (P t) (X t) := by
    simpa [X,ht] using (leastExists mk (P t) (hpos t ht)).choose_spec
  let m : ℤ := Fintype.card M
  let O := fun t => overDemand mk (X t) (P t)
  let θ := fun t => (m+1) * O t - ((X t).card : ℤ)
  have cardB t : ((X t).card : ℤ) ≤ m := by dsimp [m]; exact_mod_cast card_le_univ (X t)
  have he t : overDemand mk ∅ (P t) = 0 := by
    have hr i : req mk i ∅ (P t) = 0 := by
      obtain ⟨x,_,h⟩ := (req_spec mk (P t) i ∅).1
      simpa [setSum] using h
    simp [overDemand,hr,setSum]
  have hposθ : 0 ≤ θ T := by
    have h := spec T le_rfl
    have hn := h.1 ∅
    rw [he] at hn
    by_cases h0 : O T = 0
    · have hx : X T = ∅ := subset_empty.mp (h.2 ∅ (fun B => by
        rw [he]; exact (h.1 B).trans h0.le))
      simp [θ,h0,hx]
    · have ho : 1 ≤ O T := by change 0 ≤ O T at hn; omega
      have hm : 0 ≤ m+1 := by dsimp [m]; positivity
      dsimp [θ]
      nlinarith [mul_le_mul_of_nonneg_left ho hm,cardB T]
  let cnt := fun t => (((range t).filter (EndsWithEventA mk P D)).card : ℤ)
  have total t (ht : t ≤ T) : θ t + cnt t ≤ θ 0 := by
    induction t with
    | zero => simp [cnt]
    | succ t ih =>
      have ht' : t < T := by omega
      have it := hrun.2 t ht'
      obtain ⟨δ,hδ,H⟩ := it.1.2
      have hX : IsMinMaxOverDemanded mk (P t) (posSupp (D t)) := by simpa using H 0 le_rfl hδ
      have hx : X t = posSupp (D t) := Subset.antisymm ((spec t ht'.le).2 _ hX.1) (hX.2 _ (spec t ht'.le).1)
      obtain ⟨hdec,hsub⟩ := compareEnd mk _ _ _ (hpos t ht'.le) it _ (spec (t+1) ht)
      rw [← hx] at hdec hsub
      change O (t+1) ≤ O t at hdec
      have ih' := ih ht'.le
      have hcnt : cnt (t+1) = cnt t + if EndsWithEventA mk P D t then 1 else 0 := by
        by_cases h : EndsWithEventA mk P D t <;> simp [cnt,range_add_one,filter_insert,h]
      rw [hcnt]
      apply count_step m (O t) (O (t+1)) _ _ _ _ _ (by dsimp [m]; positivity) hdec (cardB t)
        (Int.natCast_nonneg _) _ _ ih'
      · intro eq
        exact_mod_cast card_le_card (hsub eq)
      · intro eq ev
        have hne : X t ≠ X (t+1) := fun h => ev (hx ▸ h.symm ▸ spec (t+1) ht)
        exact_mod_cast card_lt_card (ssubset_of_subset_of_ne (hsub eq) hne)
  have bound : O 0 ≤ (Fintype.card N : ℤ) * ∑ j, mk.s j := by
    have hi (i : N) : req mk i (X 0) (P 0) ≤ ∑ j, mk.s j := by
      obtain ⟨x,hx,hit⟩ := (req_spec mk (P 0) i (X 0)).1
      rw [hit]
      exact (sum_le_sum (fun j (_ : j ∈ X 0) => (hx.1 j).2)).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => mk.s_nonneg j))
    change (∑ i, _) - setSum mk.s (X 0) ≤ _
    have hs : 0 ≤ setSum mk.s (X 0) := sum_nonneg (fun j _ => mk.s_nonneg j)
    have H := sum_le_sum (s := univ) (fun i _ => hi i)
    simp at H
    linarith
  have := total T le_rfl
  change cnt T ≤ _
  dsimp [θ] at this
  have hm : 0 ≤ m+1 := by dsimp [m]; positivity
  have hb := mul_le_mul_of_nonneg_left bound hm
  dsimp [m,θ] at this hb hposθ
  linarith only [this,hb,hposθ,Int.natCast_nonneg (X 0).card]
