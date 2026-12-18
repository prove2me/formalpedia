-- Prove2me | solution 1 for OptCorrEqEFG.proposition_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:15:27.832234+00:00
-- url     : https://prove2.me/submissions/572665dc-ffa1-407e-af3a-d0ba5e0bfe72

import Theorems.hex_f8.hex_f0.Thm_OptCorrEqEFG_proposition_6
import Definitions.hex_9e.hex_e4.Def_OptCorrEqEFG_Sys
import Definitions.hex_28.hex_45.Def_OptCorrEqEFG_CorrEq
open Classical
open OptCorrEqEFG OptCorrEqEFG.EFG
variable {V : Type} [Fintype V] [DecidableEq V] (G : EFG V)

private theorem path_succ (hg : G.WellFormed) {w u : V} {l} (e : G.inEdge w = some (u,l)) :
    G.path w = G.path u ++ [(u,l)] := by
  classical
  obtain ⟨r,hr⟩ := hg.acyclic
  let below (v : V) := Finset.univ.filter (fun z => r z < r v)
  have smaller {x y : V} (h : r x < r y) : (below x).card < (below y).card := by
    apply Finset.card_lt_card
    have sub : below x ⊆ below y := fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hz).2 : r z < r x).trans h⟩
    apply (Finset.ssubset_iff_of_subset sub).2
    exact ⟨x,by simp [below,h],by simp [below]⟩
  have stable (k : ℕ) (v : V) (hk : (below v).card ≤ k) :
      G.pathAux (k+1) v = G.pathAux k v := by
    induction k generalizing v with
    | zero =>
      cases he : G.inEdge v with
      | none => simp [pathAux,he]
      | some pl => obtain ⟨p,b⟩ := pl; have := smaller (hr v p b he); omega
    | succ k ih =>
      cases he : G.inEdge v with
      | none => simp [pathAux,he]
      | some pl =>
        obtain ⟨p,b⟩ := pl
        have h := smaller (hr v p b he)
        simpa only [pathAux,he,List.append_cancel_right_eq] using
          congrArg (fun t => t ++ [(p,b)]) (ih p (by omega))
  unfold path
  rw [← stable (Fintype.card V) w (Finset.card_le_univ _)]
  simp only [pathAux,e]

private theorem root_path {w : V} (e : G.inEdge w = none) : G.path w = [] := by
  unfold path
  cases Fintype.card V <;> simp [pathAux,e]


private def lab (i : Fin G.n) (e : V × (ℚ ⊕ ℕ)) : Option (ℕ × ℕ) :=
  match G.kind e.1, e.2 with
  | .player j I, .inr a => if j = i then some (I,a) else none
  | _, _ => none

private theorem hist_step (hg : G.WellFormed) (i : Fin G.n) {w v : V} {l}
    (he : G.inEdge w = some (v,l)) :
    G.hist i w = G.hist i v ++ (lab G i (v,l)).toList := by
  change (G.path w).filterMap (lab G i) = _;rw [path_succ G hg he]
  rw [List.filterMap_append]; congr 1

private theorem at_info (hp : G.PerfectRecall) (i) (I) (v : V) (h : G.InInfo i I v) :
    G.infoHist i I = G.hist i v := by
  unfold infoHist
  split
  next he => exact hp i I _ _ (Classical.choose_spec he) h
  next he => exact (he ⟨v,h⟩).elim

private theorem hist_entry (hg : G.WellFormed) (hp : G.PerfectRecall) (i) (I a : ℕ) (v : V)
    (hm : (I,a) ∈ G.hist i v) : (G.infoHist i I ++ [(I,a)]) <+: G.hist i v := by
  obtain ⟨r,hr⟩ := hg.acyclic
  induction v using (measure r).wf.induction with
  | h v ih =>
    cases he : G.inEdge v with
    | none => simp [hist,root_path G he] at hm
    | some pl =>
      obtain ⟨u,l⟩ := pl
      rw [hist_step G hg i he] at hm ⊢
      rcases List.mem_append.mp hm with hm|hm
      · exact (ih u (hr _ _ _ he) hm).trans (List.prefix_append ..)
      · cases hk : G.kind u <;> cases l <;> simp [lab,hk] at hm ⊢
        obtain ⟨rfl,rfl,rfl⟩ := hm
        simp [at_info G hp _ _ u hk]
private theorem no_self (hg : G.WellFormed) (hp : G.PerfectRecall) (i) (I a : ℕ) :
    (I,a) ∉ G.infoHist i I := by
  intro hm
  unfold infoHist at hm
  split at hm
  next he =>
    have pref := hist_entry G hg hp i I a _ hm
    rw [at_info G hp _ _ _ (Classical.choose_spec he)] at pref
    have := pref.length_le; simp at this
  next => simp at hm

private theorem unique_info (hg : G.WellFormed) (hp : G.PerfectRecall) (i) (v : V) :
    ((G.hist i v).map Prod.fst).Nodup := by
  obtain ⟨r,hr⟩ := hg.acyclic
  induction v using (measure r).wf.induction with
  | h v ih =>
    cases he : G.inEdge v with
    | none => simp [hist,root_path G he]
    | some pl =>
      obtain ⟨u,l⟩ := pl
      have hu := ih u (hr _ _ _ he)
      rw [hist_step G hg i he,List.map_append]
      cases hk : G.kind u <;> cases l <;> simp [lab,hk,hu,List.nodup_append]
      rename_i j I b
      by_cases hij : j = i
      · subst j; simp
        intro a x hm he;subst a
        exact no_self G hg hp i I x ((at_info G hp i I u hk).symm ▸ hm)
      · simp [hij]

private noncomputable def moment (μ : G.Prof → ℝ) (h : G.HTuple) : ℝ :=
  ∑ σ, μ σ * ind (G.ProfConsH σ h)

private theorem small_sys (hg : G.WellFormed) (hp : G.PerfectRecall) (μ : G.Prof → ℝ)
    (hμ : G.IsPlan μ) (H : Finset G.HTuple) :
    ∃ S : Finset G.Prof, S.card ≤ H.card + 1 ∧ ∃ x, G.SysC S H x (moment G μ) := by
  classical
  obtain ⟨S,x,hx,hS,hcard,hmatch⟩ := proposition_6 G hg hp μ hμ H
  refine ⟨S,hcard,x,?_,?_,?_⟩
  · intro σ _
    exact ⟨hx.1 σ, hx.2 ▸ Finset.single_le_sum (fun z _ => hx.1 z) (Finset.mem_univ σ)⟩
  · rw [hS,Finset.sum_filter,← hx.2]
    apply Finset.sum_congr rfl;intro σ _;by_cases he : x σ = 0 <;> simp [he]
  · intro h hm
    rw [moment,hmatch h hm,hS,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro σ _; by_cases he : x σ = 0 <;> simp [he]

private theorem plan_of_sys {S : Finset G.Prof} {H : Finset G.HTuple} {x p}
    (hc : G.SysC S H x p) :
    ∃ μ, G.IsPlan μ ∧ ∀ h ∈ H, p h = moment G μ h := by
  classical
  refine ⟨fun σ => if σ ∈ S then x σ else 0,⟨?_,?_⟩,?_⟩
  · intro σ;dsimp only;split_ifs with hm;exact (hc.1 _ hm).1;exact le_rfl
  · simpa [Finset.sum_ite_mem] using hc.2.1
  · intro h hm
    rw [hc.2.2 h hm,moment]
    simp [ite_mul,Finset.sum_ite_mem]

private theorem sum_moment (μ : G.Prof → ℝ) (c : V → ℝ) (hs : V → G.HTuple) :
    (∑ σ, ∑ v ∈ G.leaves, μ σ * c v * ind (G.ProfConsH σ (hs v))) =
      ∑ v ∈ G.leaves, c v * moment G μ (hs v) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _;rw [moment,Finset.mul_sum]
  apply Finset.sum_congr rfl;intros;ring

private theorem threshold_moment (μ : G.Prof → ℝ) (ω : Fin G.n → ℚ) :
    G.expObj μ ω = ∑ v ∈ G.leaves, (∑ i, (ω i : ℝ) * G.util v i) * G.chanceProb v * moment G μ (G.histTuple v) := by
  unfold expObj
  have hpay (i : Fin G.n) : G.expPay μ i = ∑ v ∈ G.leaves, (G.chanceProb v * G.util v i) * moment G μ (G.histTuple v) := by
    rw [← sum_moment];unfold expPay
    apply Finset.sum_congr rfl;intro σ _;apply Finset.sum_congr rfl;intro v _
    unfold ProfCons;ring
  simp only [hpay,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro v _;simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl;intros;ring

private theorem thr_match {μ : G.Prof → ℝ} {p : G.HTuple → ℝ} (ω : Fin G.n → ℚ) (lam : ℚ)
    (hm : ∀ v ∈ G.leaves, p (G.histTuple v) = moment G μ (G.histTuple v)) :
    G.SysThreshold ω lam p ↔ (lam : ℝ) ≤ G.expObj μ ω := by
  rw [threshold_moment];unfold SysThreshold
  exact iff_of_eq (congrArg _ (Finset.sum_congr rfl (fun v hv => by rw [hm v hv])))


private abbrev Hist := List (ℕ × ℕ)
private theorem cut_unique (s t u v : Hist) (I a b : ℕ)
    (he : s ++ (I,a) :: t = u ++ (I,b) :: v) (hn : ((s ++ (I,a) :: t).map Prod.fst).Nodup) : s = u := by
  classical
  have idx (p q : Hist) (c : ℕ) (hp : ((p ++ (I,c) :: q).map Prod.fst).Nodup) :
      ((p ++ (I,c) :: q).map Prod.fst).idxOf I = p.length := by
    simp only [List.map_append,List.map_cons, List.nodup_append] at hp
    have hh : I ∉ p.map Prod.fst := fun hm => hp.2.2 _ hm _ (List.mem_cons_self ..) rfl
    simp [List.map_append,List.idxOf_append,hh]
  have lhs := idx s t a hn
  have rhs := idx u v b (he ▸ hn)
  rw [he,rhs] at lhs
  have ht := congrArg (List.take s.length) he
  simpa [← lhs] using ht

private theorem info_at_cut (hg : G.WellFormed) (hp : G.PerfectRecall) (i) (v : V)
    (h t : Hist) (J a) (hv : G.hist i v = h ++ (J,a)::t) : G.infoHist i J = h := by
  have hm : (J,a) ∈ G.hist i v := hv ▸ List.mem_append_right _ (List.mem_cons_self ..)
  obtain ⟨r,hr⟩ := hist_entry G hg hp i J a v hm
  have he : G.infoHist i J ++ (J,a)::r = h ++ (J,a)::t := by simpa [List.append_assoc,hv] using hr
  apply cut_unique _ _ _ _ _ _ _ he
  rw [he,← hv];exact unique_info G hg hp i v

private noncomputable def utilityAt (w : V → ℝ) (i : Fin G.n) (h : Hist) : ℝ :=
  ∑ v ∈ G.leaves, ind (G.hist i v = h) * w v

private def consistentTail (i : Fin G.n) (β : G.Strat i) (h : Hist) (v : V) : Prop :=
  h <+: G.hist i v ∧ G.StratCons β ((G.hist i v).drop h.length)

private noncomputable def tailVal (w : V → ℝ) (i : Fin G.n) (β : G.Strat i) (h : Hist) : ℝ :=
  ∑ v ∈ G.leaves, ind (consistentTail G i β h v) * w v

private theorem branch_leaf (hg : G.WellFormed) (hp : G.PerfectRecall) (i)
    (β : G.Strat i) (h : Hist) (v : V) :
    ind (consistentTail G i β h v) =
      ind (G.hist i v = h) + ∑ J : Fin (G.numInfo i), ind (G.infoHist i J.val = h) *
        ind (consistentTail G i β (h ++ [(J.val,(β J).val)]) v) := by
  classical
  by_cases pre : h <+: G.hist i v
  · obtain ⟨t,ht⟩ := pre
    cases t with
    | nil =>
      have hh : G.hist i v = h := by simpa using ht.symm
      have no (J : Fin (G.numInfo i)) : ¬ consistentTail G i β (h ++ [(J.val,(β J).val)]) v := by
        intro hh';have hl := hh'.1.length_le;rw [hh] at hl;simp at hl
      have hx : consistentTail G i β h v := by simp [consistentTail,hh,StratCons]
      simp [ind,no,hx,hh]
    | cons p t =>
      obtain ⟨j,b⟩ := p
      have hv := ht.symm
      have ne : G.hist i v ≠ h := by intro eq;have := congrArg List.length (ht.trans eq);simp at this
      have ht0 : consistentTail G i β h v ↔ G.stratAct β j = some b ∧ G.StratCons β t := by
        simp [consistentTail,hv,StratCons]
      have htn (J : Fin (G.numInfo i)) :
          consistentTail G i β (h ++ [(J.val,(β J).val)]) v ↔
            (J.val = j ∧ (β J).val = b) ∧ G.StratCons β t := by
        unfold consistentTail;rw [hv]
        simp [List.append_assoc]
      by_cases hj : j < G.numInfo i
      · let J : Fin (G.numInfo i) := ⟨j,hj⟩
        have hc := info_at_cut G hg hp i v h t j b hv
        rw [Finset.sum_eq_single J]
        · simp only [ht0,htn,ind,ne,if_false,zero_add]
          change (if G.stratAct β j = some b ∧ G.StratCons β t then _ else _) = _
          simp [J,hc,stratAct,hj]
        · intro K _ hK
          have hkv : K.val ≠ j := fun he => hK (Fin.ext he)
          simp [ind,htn,hkv]
        · simp
      · have hk (J : Fin (G.numInfo i)) : J.val ≠ j := fun e => hj (e ▸ J.isLt)
        simp [ht0,htn,stratAct,hj,ind,ne,hk]
  · have no (J : Fin (G.numInfo i)) : ¬ consistentTail G i β (h ++ [(J.val,(β J).val)]) v :=
      fun h' => pre ((List.prefix_append ..).trans h'.1)
    have ne : G.hist i v ≠ h := fun eq => pre (eq ▸ List.prefix_refl _)
    have hn : ¬ consistentTail G i β h v := fun c => pre c.1
    simp [ind,no,ne,hn]

private theorem tail_rec (hg : G.WellFormed) (hp : G.PerfectRecall) (w : V → ℝ) (i)
    (β : G.Strat i) (h : Hist) :
    tailVal G w i β h = utilityAt G w i h + ∑ J : Fin (G.numInfo i),
      ind (G.infoHist i J.val = h) * tailVal G w i β (h ++ [(J.val,(β J).val)]) := by
  unfold tailVal utilityAt
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (G.numInfo i)))) (t := G.leaves),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro v _
  rw [branch_leaf G hg hp,add_mul,Finset.sum_mul]
  congr 1;apply Finset.sum_congr rfl;intros;ring

private theorem act_pos (hg : G.WellFormed) (i) (J : Fin (G.numInfo i)) : 0 < G.numAct i J.val := by
  obtain ⟨u,hu⟩ := hg.info_nonempty i _ J.isLt
  exact (hg.player_node u i J.val hu).2.1

private noncomputable def pick {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) : Fin n :=
  Classical.choose (Finset.exists_max_image Finset.univ f ⟨⟨0,hn⟩,Finset.mem_univ _⟩)

private theorem pick_ge {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) (a : Fin n) : f a ≤ f (pick hn f) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ f ⟨⟨0,hn⟩,Finset.mem_univ _⟩)).2 a (Finset.mem_univ _)

private noncomputable def cap (i : Fin G.n) := ∑ J : Fin (G.numInfo i), (G.infoHist i J.val).length

private theorem le_cap (i : Fin G.n) (J : Fin (G.numInfo i)) : (G.infoHist i J.val).length ≤ cap G i :=
  Finset.single_le_sum (f := fun J : Fin (G.numInfo i) => (G.infoHist i J.val).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ J)

private noncomputable def boundedValue (hg : G.WellFormed) (w : V → ℝ) (i : Fin G.n) : ℕ → Hist → ℝ
  | 0,h => utilityAt G w i h
  | k+1,h => utilityAt G w i h + ∑ J : Fin (G.numInfo i), ind (G.infoHist i J.val = h) *
      let f := fun a : Fin (G.numAct i J.val) => boundedValue hg w i k (h ++ [(J.val,a.val)])
      f (pick (act_pos G hg i J) f)

private noncomputable def bestH (hg : G.WellFormed) (w : V → ℝ) (i : Fin G.n) (h : Hist) :=
  boundedValue G hg w i (cap G i + 1 - h.length) h

private noncomputable def bestStrat (hg : G.WellFormed) (w : V → ℝ) (i : Fin G.n) : G.Strat i :=
  fun J => pick (act_pos G hg i J) (fun a => bestH G hg w i (G.infoHist i J.val ++ [(J.val,a.val)]))

private noncomputable def bestI (hg : G.WellFormed) (w : V → ℝ) (i : Fin G.n) (J : Fin (G.numInfo i)) :=
  bestH G hg w i (G.infoHist i J.val ++ [(J.val,(bestStrat G hg w i J).val)])

private theorem bestI_ge (hg : G.WellFormed) (w : V → ℝ) (i) (J : Fin (G.numInfo i)) (a : Fin (G.numAct i J.val)) :
    bestH G hg w i (G.infoHist i J.val ++ [(J.val,a.val)]) ≤ bestI G hg w i J :=
  pick_ge (act_pos G hg i J) (fun a => bestH G hg w i (G.infoHist i J.val ++ [(J.val,a.val)])) a

private theorem best_rec (hg : G.WellFormed) (w : V → ℝ) (i) (h : Hist) :
    bestH G hg w i h = utilityAt G w i h + ∑ J : Fin (G.numInfo i),
      ind (G.infoHist i J.val = h) * bestI G hg w i J := by
  classical
  by_cases hl : h.length ≤ cap G i
  · have he : cap G i + 1 - h.length = (cap G i - h.length) + 1 := by omega
    rw [bestH,he,boundedValue]
    congr 1;apply Finset.sum_congr rfl;intro J _
    by_cases hj : G.infoHist i J.val = h
    · have k (a : Fin (G.numAct i J.val)) :
          cap G i + 1 - (G.infoHist i J.val ++ [(J.val,a.val)]).length = cap G i - h.length := by simp [hj]
      simp only [bestI,bestStrat,bestH,hj,List.length_append,List.length_singleton,Nat.add_sub_add_right]
    · simp [ind,hj]
  · have k : cap G i + 1 - h.length = 0 := by omega
    have hj (J : Fin (G.numInfo i)) : G.infoHist i J.val ≠ h := fun he => hl (he ▸ le_cap G i J)
    simp [bestH,k,boundedValue,ind,hj]

private theorem optimal_tail (hg : G.WellFormed) (hp : G.PerfectRecall) (w : V → ℝ) (i)
    (β : G.Strat i) (h : Hist) :
    tailVal G w i β h ≤ bestH G hg w i h ∧ tailVal G w i (bestStrat G hg w i) h = bestH G hg w i h := by
  classical
  rw [tail_rec G hg hp w i β h,tail_rec G hg hp w i (bestStrat G hg w i) h,best_rec G hg w i h]
  refine ⟨add_le_add le_rfl (Finset.sum_le_sum ?_),congrArg (utilityAt G w i h + ·) (Finset.sum_congr rfl ?_)⟩
  · intro J _
    by_cases hj : G.infoHist i J.val = h
    · have hlen := le_cap G i J
      obtain ⟨le,_⟩ := optimal_tail hg hp w i β (h ++ [(J.val,(β J).val)])
      simp [ind,hj];exact le.trans (hj ▸ bestI_ge G hg w i J (β J))
    · simp [ind,hj]
  · intro J _
    by_cases hj : G.infoHist i J.val = h
    · have hlen := le_cap G i J
      obtain ⟨_,eq⟩ := optimal_tail hg hp w i β (h ++ [(J.val,(bestStrat G hg w i J).val)])
      simpa [bestI,hj,ind] using eq
    · simp [ind,hj]
termination_by cap G i + 1 - h.length
decreasing_by all_goals simp only [List.length_append,List.length_singleton];rw [hj] at hlen;omega

private theorem leaf_extends (hg : G.WellFormed) (i : Fin G.n) (v : V) :
    ∃ z ∈ G.leaves, G.hist i v <+: G.hist i z := by
  classical
  obtain ⟨r,hr⟩ := hg.acyclic
  let m := ∑ t, r t
  have hb (t : V) : r t ≤ m := Finset.single_le_sum (fun z _ => Nat.zero_le (r z)) (Finset.mem_univ t)
  induction v using (measure (fun t => m - r t)).wf.induction with
  | h v ih =>
    by_cases hl : G.IsLeaf v
    · exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩,List.prefix_refl _⟩
    have child : ∃ z l, G.inEdge z = some (v,l) := by
      cases hv : G.kind v with
      | leaf u => exact (hl ⟨u,hv⟩).elim
      | player j J =>
        have hh := hg.player_node v j J hv
        obtain ⟨z,hz,_⟩ := hh.2.2.2 0 hh.2.1
        exact ⟨z,_,hz⟩
      | chance =>
        by_contra! no
        have hs := hg.chance_sum v hv
        simp [no] at hs
    obtain ⟨z,l,hz⟩ := child
    have hlt := hr z v l hz
    have rel : m - r z < m - r v := by have := hb z;omega
    obtain ⟨w,hw,pre⟩ := ih z rel
    refine ⟨w,hw,List.IsPrefix.trans (l₂ := G.hist i z) ?_ pre⟩
    rw [hist_step G hg i hz];exact List.prefix_append ..

private theorem action_extends (hg : G.WellFormed) (hp : G.PerfectRecall)
    (i) (J : Fin (G.numInfo i)) (a : Fin (G.numAct i J.val)) :
    ∃ v ∈ G.leaves, G.infoHist i J.val ++ [(J.val,a.val)] <+: G.hist i v := by
  obtain ⟨u,hu⟩ := hg.info_nonempty i _ J.isLt
  obtain ⟨z,hz,_⟩ := (hg.player_node u i _ hu).2.2.2 _ a.isLt
  obtain ⟨v,hv,hp'⟩ := leaf_extends G hg i z
  refine ⟨v,hv,?_⟩
  rw [at_info G hp i J.val u hu];simpa [hist_step G hg i hz,lab,show G.kind u = _ from hu] using hp'

private theorem below_general (hg : G.WellFormed) (i) (I) (v : V) :
    G.BelowInfo i I v ↔ G.InInfo i I v ∨ ∃ a, (I,a) ∈ G.hist i v := by
  constructor
  · rintro ⟨u,hu,rfl|⟨l,hm⟩⟩
    · exact Or.inl hu
    · have exists_edge (z : V) (hm' : (u,l) ∈ G.path z) : ∃ w, G.inEdge w = some (u,l) := by
        obtain ⟨r,hr⟩ := hg.acyclic
        induction z using (measure r).wf.induction with
        | h z ih =>
          cases he : G.inEdge z with
          | none => simp [root_path G he] at hm'
          | some pl =>
            obtain ⟨p,b⟩ := pl
            rw [path_succ G hg he] at hm'
            rcases List.mem_append.mp hm' with hm'|hm'
            · exact ih p (hr _ _ _ he) hm'
            · simp only [List.mem_singleton] at hm'
              exact ⟨z,hm'.symm ▸ he⟩
      obtain ⟨w,hw⟩ := exists_edge v hm
      obtain ⟨a,rfl,_⟩ := (hg.player_node u i I hu).2.2.1 _ _ hw
      refine Or.inr ⟨a,List.mem_filterMap.mpr ⟨_,hm,?_⟩⟩
      simp [show G.kind u = _ from hu]
  · rintro (h|⟨a,ha⟩)
    · exact ⟨v,h,Or.inl rfl⟩
    · obtain ⟨⟨u,l⟩,hm,hu⟩ := List.mem_filterMap.mp ha
      change lab G i (u,l) = some (I,a) at hu
      cases hk : G.kind u <;> cases l <;> simp [lab,hk] at hu
      obtain ⟨rfl,rfl,rfl⟩ := hu
      exact ⟨u,hk,Or.inr ⟨_,hm⟩⟩

private theorem member_of_pre {α : Type} {x : α} {h t : List α}
    (hp : h ++ [x] <+: t) : x ∈ t := hp.subset (by simp)


private theorem below_leaf (hg : G.WellFormed) (i) (I) {v : V} (hl : G.IsLeaf v) :
    G.BelowInfo i I v ↔ ∃ a, (I,a) ∈ G.hist i v := by
  rw [below_general G hg];apply or_iff_right
  intro hi;obtain ⟨u,hu⟩ := hl
  cases (show G.kind v = _ from hi).symm.trans hu

private theorem prec_iff (hg : G.WellFormed) (hp : G.PerfectRecall) (i) (I : ℕ) (J : Fin (G.numInfo i)) :
    G.InfoPrec i I J.val ↔ I = J.val ∨ ∃ b, (I,b) ∈ G.infoHist i J.val := by
  constructor
  · rintro ⟨u,v,hu,hv,hr⟩
    rcases (below_general G hg i I v).mp ⟨u,hu,hr⟩ with hi|hm
    · exact Or.inl (NodeKind.player.inj ((show G.kind v = _ from hi).symm.trans hv)).2
    · exact Or.inr (at_info G hp _ _ _ hv ▸ hm)
  · obtain ⟨v,hv⟩ := hg.info_nonempty i _ J.isLt
    rintro (rfl|hm)
    · exact ⟨v,v,hv,hv,Or.inl rfl⟩
    · rw [at_info G hp _ _ _ hv] at hm
      obtain ⟨u,hu,hr⟩ := (below_general G hg i I v).mpr (Or.inr hm)
      exact ⟨u,v,hu,hv,hr⟩

private theorem before_not_prec (hg : G.WellFormed) (hp : G.PerfectRecall) (i) (I : Fin (G.numInfo i))
    (p : ℕ × ℕ) (hm : p ∈ G.infoHist i I.val) : ¬ G.InfoPrec i I.val p.1 := by
  obtain ⟨v,hv⟩ := hg.info_nonempty i _ I.isLt
  have he := at_info G hp _ _ _ hv
  rcases p with ⟨j,a⟩
  have pre := hist_entry G hg hp i j a v (he ▸ hm)
  intro h
  obtain ⟨u,z,hu,hz,hr⟩ := h
  rcases (below_general G hg i I.val z).mp ⟨u,hu,hr⟩ with hs|⟨c,hc⟩
  · have hh := (NodeKind.player.inj ((show G.kind z = _ from hs).symm.trans hz)).2
    change I.val = j at hh;subst j
    exact no_self G hg hp i I.val a hm
  · have pre' := hist_entry G hg hp i I.val c z hc
    rw [←at_info G hp _ _ _ hz] at pre'
    rw [←he] at pre
    have h1 := pre.length_le;have h2 := pre'.length_le
    simp only [List.length_append,List.length_singleton] at h1 h2;omega

private theorem after_prec (hg : G.WellFormed) (hp : G.PerfectRecall) (i) (I : ℕ)
    (v : V) (h t : Hist) (b : ℕ) (he : G.hist i v = h ++ (I,b)::t)
    (p : ℕ × ℕ) (hm : p ∈ t) : G.InfoPrec i I p.1 := by
  obtain ⟨l,r,eq⟩ := List.append_of_mem hm
  have hc : G.hist i v = (h ++ (I,b)::l) ++ p :: r := by rw [he,eq];simp
  have hJ := info_at_cut G hg hp i v _ r p.1 p.2 hc
  have memJ : p ∈ G.hist i v := by simp [hc]
  obtain ⟨⟨z,e⟩,_,hz⟩ := List.mem_filterMap.mp memJ
  change lab G i (z,e) = some p at hz
  cases hk : G.kind z <;> cases e <;> simp [lab,hk] at hz
  rename_i j J a
  obtain ⟨rfl,hp'⟩ := hz
  cases hp'
  have hl := (hg.player_node z _ _ hk).1
  apply (prec_iff G hg hp _ I ⟨_,hl⟩).mpr;refine Or.inr ⟨b,?_⟩;dsimp only at hJ;rw [hJ];simp

private theorem strat_override {i : Fin G.n} (σ β : G.Strat i) (D : ℕ → Prop) (k : ℕ) :
    G.stratAct (G.override σ β D) k = if D k then G.stratAct β k else G.stratAct σ k := by
  classical
  by_cases hk : k < G.numInfo i <;> by_cases hD : D k <;> simp [stratAct,override,hk,hD]

private theorem subtree_split (hg : G.WellFormed) (hp : G.PerfectRecall) (σ : G.Prof)
    (i : Fin G.n) (I : Fin (G.numInfo i)) (β : G.Strat i) (v : V) (hl : G.IsLeaf v) :
    (G.ProfCons (G.deviate σ i (G.override (σ i) β (G.InfoPrec i I.val))) v ∧ G.BelowInfo i I.val v) ↔
    consistentTail G i β (G.infoHist i I.val ++ [(I.val,(β I).val)]) v ∧ G.ProfConsH σ (G.devEFCCE v i I.val) := by
  classical
  by_cases hb : G.BelowInfo i I.val v
  · obtain ⟨a,ha⟩ := (below_leaf G hg i _ hl).mp hb
    obtain ⟨t,ht⟩ := hist_entry G hg hp i _ _ v ha
    have he : G.hist i v = G.infoHist i I.val ++ (I.val,a)::t := by simpa [List.append_assoc] using ht.symm
    have hi := (prec_iff G hg hp i I.val I).mpr (Or.inl rfl)
    have htail : consistentTail G i β (G.infoHist i I.val ++ [(I.val,(β I).val)]) v ↔
        (β I).val = a ∧ G.StratCons β t := by
      unfold consistentTail;rw [he];simp
    have own : G.StratCons (G.override (σ i) β (G.InfoPrec i I.val)) (G.hist i v) ↔
        G.StratCons (σ i) (G.infoHist i I.val) ∧ (β I).val = a ∧ G.StratCons β t := by
      constructor
      · intro h
        refine ⟨?_,?_,?_⟩
        · intro p hm;simpa [strat_override,before_not_prec G hg hp i I p hm] using h p (by simp [he,hm])
        · simpa [strat_override,override,hi,stratAct,I.isLt] using h (I.val,a) (by simp [he])
        · intro p hm;simpa [strat_override,after_prec G hg hp i _ v _ _ a he p hm] using h p (by simp [he,hm])
      · rintro ⟨h0,h1,h2⟩ p hm
        rw [he] at hm
        rcases List.mem_append.mp hm with hm|hm
        · simpa [strat_override,before_not_prec G hg hp i I p hm] using h0 p hm
        · rcases List.mem_cons.mp hm with rfl|hm
          · simp [strat_override,override,hi,stratAct,I.isLt,h1]
          · simpa [strat_override,after_prec G hg hp i _ v _ _ a he p hm] using h2 p hm
    rw [htail,and_iff_left hb]
    constructor
    · intro h
      have hI := own.mp (by simpa [deviate,histTuple] using h i)
      refine ⟨hI.2,?_⟩;intro j
      by_cases hj : j = i
      · subst j;simpa [devEFCCE] using hI.1
      · simpa [devEFCCE,deviate,Function.update_of_ne hj] using h j
    · rintro ⟨⟨h1,h2⟩,hc⟩ j
      by_cases hj : j = i
      · subst j;simpa [deviate,histTuple] using own.mpr ⟨by simpa [devEFCCE] using hc i,h1,h2⟩
      · simpa [devEFCCE,deviate,Function.update_of_ne hj] using hc j
  · have ht : ¬ consistentTail G i β (G.infoHist i I.val ++ [(I.val,(β I).val)]) v :=
      fun h => hb ((below_leaf G hg i _ hl).mpr ⟨_,member_of_pre h.1⟩)
    simp [hb,ht]

private theorem next_prec (hg : G.WellFormed) (hp : G.PerfectRecall) (i) (I J K : Fin (G.numInfo i))
    (a : ℕ) (hij : G.InfoPrec i I.val J.val) (hk : G.infoHist i K.val = G.infoHist i J.val ++ [(J.val,a)]) :
    G.InfoPrec i I.val K.val := by
  apply (prec_iff G hg hp _ _ _).mpr;apply Or.inr;rw [hk]
  rcases (prec_iff G hg hp i _ _).mp hij with h|⟨b,hb⟩
  · exact ⟨a,by simp [h]⟩
  · exact ⟨b,List.mem_append_left _ hb⟩

private theorem branch_bound (hg : G.WellFormed) (hp : G.PerfectRecall) (w : V → ℝ) (i)
    (I : Fin (G.numInfo i)) (d : ℕ → ℝ) (da : ℕ → ℕ → ℝ)
    (hr : ∀ (J : Fin (G.numInfo i)) (a : Fin (G.numAct i J.val)), G.InfoPrec i I.val J.val →
      da J.val a.val = utilityAt G w i (G.infoHist i J.val ++ [(J.val,a.val)]) +
      ∑ K : Fin (G.numInfo i), ind (G.infoHist i K.val = G.infoHist i J.val ++ [(J.val,a.val)]) * d K.val)
    (hla : ∀ (J : Fin (G.numInfo i)) (a : Fin (G.numAct i J.val)), G.InfoPrec i I.val J.val → da J.val a.val ≤ d J.val)
    (β : G.Strat i) (J : Fin (G.numInfo i)) (hj : G.InfoPrec i I.val J.val) :
    tailVal G w i β (G.infoHist i J.val ++ [(J.val,(β J).val)]) ≤ d J.val := by
  apply le_trans _ (hla J (β J) hj)
  rw [hr J (β J) hj,tail_rec G hg hp w i β]
  apply add_le_add le_rfl;apply Finset.sum_le_sum;intro K _
  by_cases he : G.infoHist i K.val = G.infoHist i J.val ++ [(J.val,(β J).val)]
  · have hK := next_prec G hg hp i I J K _ hj he
    have hl := le_cap G i K
    have hh := branch_bound hg hp w i I d da hr hla β K hK
    rw [← he,ind,if_pos rfl,one_mul,one_mul];exact hh
  · simp [ind,he]
termination_by cap G i - (G.infoHist i J.val).length
decreasing_by rw [he] at hl ⊢;simp only [List.length_append,List.length_singleton] at hl ⊢;omega

private noncomputable def infoBest (hg : G.WellFormed) (w : V → ℝ) (i : Fin G.n) (j : ℕ) :=
  if hj : j < G.numInfo i then bestI G hg w i ⟨j,hj⟩ else 0
private noncomputable def actBest (hg : G.WellFormed) (w : V → ℝ) (i : Fin G.n) (j a : ℕ) :=
  bestH G hg w i (G.infoHist i j ++ [(j,a)])

private theorem act_rec (hg : G.WellFormed) (w : V → ℝ) (i : Fin G.n) (j a : ℕ) :
    actBest G hg w i j a = utilityAt G w i (G.infoHist i j ++ [(j,a)]) +
      ∑ K : Fin (G.numInfo i), ind (G.infoHist i K.val = G.infoHist i j ++ [(j,a)]) * infoBest G hg w i K.val := by
  unfold actBest;rw [best_rec];simp [infoBest]

private theorem act_le (hg : G.WellFormed) (w : V → ℝ) (i) (J : Fin (G.numInfo i)) (a : Fin (G.numAct i J.val)) :
    actBest G hg w i J.val a.val ≤ infoBest G hg w i J.val := by simpa [actBest,infoBest] using bestI_ge G hg w i J a

private theorem best_root (hg : G.WellFormed) (hp : G.PerfectRecall) (w : V → ℝ) (i) (I : Fin (G.numInfo i)) :
    infoBest G hg w i I.val = tailVal G w i (bestStrat G hg w i)
        (G.infoHist i I.val ++ [(I.val,(bestStrat G hg w i I).val)]) := by
  simp only [infoBest,dif_pos I.isLt,bestI]
  exact (optimal_tail G hg hp w i (bestStrat G hg w i) _).2.symm

private theorem aggregate (μ : G.Prof → ℝ) (i : Fin G.n) (A B : G.Prof → V → Prop)
    (C : V → Prop) (h : V → G.HTuple)
    (he : ∀ σ v, v ∈ G.leaves → (A σ v ∧ B σ v ↔ C v ∧ G.ProfConsH σ (h v))) :
    (∑ σ, ∑ v ∈ G.leaves, μ σ * G.chanceProb v * G.util v i * ind (A σ v) * ind (B σ v)) =
     ∑ v ∈ G.leaves, ind (C v) * G.util v i * G.chanceProb v * moment G μ (h v) := by
  rw [← sum_moment]
  apply Finset.sum_congr rfl;intro σ _
  apply Finset.sum_congr rfl;intro v hv
  have hh := he σ v hv
  by_cases ha : A σ v <;> by_cases hb : B σ v <;> by_cases hc : C v <;>
    by_cases hd : G.ProfConsH σ (h v) <;> simp_all [ind] <;> ring


private theorem aggregate3 (μ : G.Prof → ℝ) (i : Fin G.n) (A B D : G.Prof → V → Prop)
    (C : V → Prop) (h : V → G.HTuple)
    (he : ∀ σ v, v ∈ G.leaves → ((A σ v ∧ B σ v) ∧ D σ v ↔ C v ∧ G.ProfConsH σ (h v))) :
    (∑ σ, ∑ v ∈ G.leaves, μ σ * G.chanceProb v * G.util v i * ind (A σ v) * ind (B σ v) * ind (D σ v)) =
     ∑ v ∈ G.leaves, ind (C v) * G.util v i * G.chanceProb v * moment G μ (h v) := by
  rw [← aggregate G μ i _ _ _ _ he]
  apply Finset.sum_congr rfl;intro σ _
  apply Finset.sum_congr rfl;intro v _
  by_cases ha : A σ v <;> by_cases hb : B σ v <;> simp [ind,ha,hb]

private theorem agent_tuple (σ : G.Prof) (v : V) (i : Fin G.n) (I : Fin (G.numInfo i))
    (a : Fin (G.numAct i I.val)) :
    G.ProfConsH σ (G.devEFCE v i I.val a.val) ↔ G.ProfConsH σ (G.devEFCCE v i I.val) ∧ σ i I = a := by
  classical
  have mid : G.stratAct (σ i) I.val = some a.val ↔ σ i I = a := by simp [stratAct,I.isLt,Fin.ext_iff]
  have cons (s : List (ℕ × ℕ)) : G.StratCons (σ i) (s ++ [(I.val,a.val)] ) ↔
      G.StratCons (σ i) s ∧ σ i I = a := by
    unfold StratCons; simp only [List.mem_append,List.mem_singleton,or_imp,forall_and]
    grind
  constructor
  · intro h
    have hi := h i
    simp only [devEFCE,Function.update_self] at hi
    obtain ⟨hh,ha⟩ := cons _ |>.mp hi
    refine ⟨?_,ha⟩; intro j
    by_cases hji : j = i
    · subst j;simpa [devEFCCE] using hh
    · simpa [devEFCCE,devEFCE,Function.update_of_ne hji] using h j
  · rintro ⟨h,ha⟩ j
    by_cases hji : j = i
    · subst j;simp only [devEFCE,Function.update_self];apply (cons _).mpr
      exact ⟨by simpa [devEFCCE] using h i,ha⟩
    · simpa [devEFCCE,devEFCE,Function.update_of_ne hji] using h j

private noncomputable def earnA (p : G.HTuple → ℝ) (i : Fin G.n) (I a : ℕ) : ℝ :=
  ∑ v ∈ G.leaves, G.util v i * G.chanceProb v * p (G.histTuple v) * ind ((I,a) ∈ G.hist i v)

private noncomputable def subW (p : G.HTuple → ℝ) (i : Fin G.n) (I a : ℕ) (v : V) :=
  G.util v i * G.chanceProb v * p (G.devEFCE v i I a)

private theorem sub_values (hg : G.WellFormed) (hp : G.PerfectRecall) (μ : G.Prof → ℝ)
    (p : G.HTuple → ℝ) (hm : ∀ h ∈ G.relEFCE, p h = moment G μ h) (i : Fin G.n)
    (I : Fin (G.numInfo i)) (a : Fin (G.numAct i I.val)) (β : G.Strat i) :
    ((∑ σ, ∑ v ∈ G.leaves, μ σ * G.chanceProb v * G.util v i *
      ind (G.ProfCons (G.deviate σ i (G.override (σ i) β (G.InfoPrec i I.val))) v) * ind (σ i I = a) * ind (G.BelowInfo i I.val v)) =
       tailVal G (subW G p i I.val a.val) i β (G.infoHist i I.val ++ [(I.val,(β I).val)])) ∧
    ((∑ σ, ∑ v ∈ G.leaves, μ σ * G.chanceProb v * G.util v i * ind (G.ProfCons σ v) * ind (σ i I = a) * ind (G.BelowInfo i I.val v)) =
      earnA G p i I.val a.val) := by
  constructor
  · have split (σ : G.Prof) (v : V) (hv : v ∈ G.leaves) :
        ((G.ProfCons (G.deviate σ i (G.override (σ i) β (G.InfoPrec i I.val))) v ∧ σ i I = a) ∧ G.BelowInfo i I.val v) ↔
        consistentTail G i β (G.infoHist i I.val ++ [(I.val,(β I).val)]) v ∧ G.ProfConsH σ (G.devEFCE v i I.val a.val) := by
      rw [agent_tuple]
      have := subtree_split G hg hp σ i I β v (Finset.mem_filter.mp hv).2
      tauto
    rw [aggregate3 G μ i _ _ _ _ _ split]
    unfold tailVal subW
    apply Finset.sum_congr rfl;intro v hv
    have mem : G.devEFCE v i I.val a.val ∈ G.relEFCE := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨I,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,Finset.mem_image_of_mem _ hv⟩⟩⟩)
    rw [hm _ mem];ring
  · have honest (σ : G.Prof) (v : V) (hv : v ∈ G.leaves) :
        ((G.ProfCons σ v ∧ σ i I = a) ∧ G.BelowInfo i I.val v) ↔
        ((I.val,a.val) ∈ G.hist i v) ∧ G.ProfConsH σ (G.histTuple v) := by
      rw [below_leaf G hg i I.val (Finset.mem_filter.mp hv).2]
      constructor
      · rintro ⟨⟨hc,ha⟩,z,hz⟩
        have he := hc i (I.val,z) hz
        simp [stratAct,I.isLt,ha] at he
        exact ⟨he ▸ hz,hc⟩
      · rintro ⟨hv,hc⟩
        have he := hc i (I.val,a.val) hv
        exact ⟨⟨hc,Fin.ext (by simpa [stratAct,I.isLt] using he)⟩,_,hv⟩
    rw [aggregate3 G μ i _ _ _ _ _ honest]
    unfold earnA
    apply Finset.sum_congr rfl;intro v hv
    rw [hm _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv))]
    ring

private theorem sub_util (p : G.HTuple → ℝ) (i : Fin G.n) (I a : ℕ) (h : Hist) :
    utilityAt G (subW G p i I a) i h =
      ∑ v ∈ G.leaves, ind (G.hist i v = h) * G.util v i * G.chanceProb v * p (G.devEFCE v i I a) := by
  unfold utilityAt subW;apply Finset.sum_congr rfl;intros;ring

theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : EFG V) (hG : G.WellFormed)
    (hPR : G.PerfectRecall) (ω : Fin G.n → ℚ) (lam : ℚ) :
    (∃ μ : G.Prof → ℝ, G.IsPlan μ ∧ G.IsEFCE μ ∧ (lam : ℝ) ≤ G.expObj μ ω) ↔
      ∃ S : Finset G.Prof, S.card ≤ G.relEFCE.card + 1 ∧ G.SysEFCE ω lam S := by
  classical
  constructor
  · rintro ⟨μ,hμ,eq,thr⟩
    let p := moment G μ
    obtain ⟨S,hS,x,hc⟩ := small_sys G hG hPR μ hμ G.relEFCE
    refine ⟨S,hS,x,p,earnA G p,fun i I a => infoBest G hG (subW G p i I a) i,
      fun i I a => actBest G hG (subW G p i I a) i,hc,fun _ _ _ => rfl,?_,?_,?_,(thr_match G ω lam (fun _ _ => rfl)).mpr thr⟩
    · intro i I a J b _;dsimp only;rw [act_rec,sub_util]
    · intro i I a J b _;exact act_le G hG _ i J b
    · intro i I a
      let β := bestStrat G hG (subW G p i I.val a.val) i
      have h := eq i I a β
      obtain ⟨hd,he⟩ := sub_values G hG hPR μ p (fun _ _ => rfl) i I a β
      rw [hd,he] at h
      exact (best_root G hG hPR _ i I).le.trans h
  · rintro ⟨S,_,x,p,e,d,da,hc,he,hr,ha,hle,ht⟩
    obtain ⟨μ,hμ,hm⟩ := plan_of_sys G hc
    refine ⟨μ,hμ,?_,(thr_match G ω lam (fun v hv => hm _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)))).mp ht⟩
    intro i I a β
    obtain ⟨hd',he'⟩ := sub_values G hG hPR μ p hm i I a β
    rw [hd',he']
    apply le_trans _ ((hle i I a).trans_eq (he i I a))
    refine branch_bound G hG hPR (subW G p i I.val a.val) i I (d i I.val a.val) (da i I.val a.val) ?_ (ha i I a) β I ((prec_iff G hG hPR i _ _).mpr (Or.inl rfl))
    intro J b hj;rw [sub_util];exact hr i I a J b hj
