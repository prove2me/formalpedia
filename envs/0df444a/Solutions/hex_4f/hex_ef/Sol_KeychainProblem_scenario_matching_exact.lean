-- Prove2me | solution 1 for KeychainProblem.scenario_matching_exact
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:49:20.957055+00:00
-- url     : https://prove2.me/submissions/9c3b3a60-c3f0-45bc-9240-d6b4059c5670

import Definitions.hex_30.hex_31.Def_KeychainProblem_ScenarioGraph
import Theorems.hex_9a.hex_c9.Thm_KeychainProblem_protocol2_optimal


namespace KCExploit
open KeychainProblem
variable {n : ℕ}

theorem pure_step {π : KPolicy n} {h : Hist n} {C : Finset (Fin n)} {a : Option (Fin n)}
    (ha : π h C = PMF.pure a) (K : Finset (Fin n)) (cs : List (Finset (Fin n))) :
    runReward π K (C::cs) h = (if hit K a then 1 else 0) + runReward π K cs (h ++ [(C,a,hit K a)]) := by
  rw [runReward,ha]
  simp only [PMF.pure_apply,apply_ite ENNReal.toReal,ENNReal.toReal_one,ENNReal.toReal_zero,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem identified_step (h : Hist n) (C : Finset (Fin n)) (a : Option (Fin n)) (b : Bool) :
    identified (h ++ [(C,a,b)]) = identified h ∪ (if b then a.toFinset else ∅) := by
  ext k
  cases a <;> cases b <;> simp [identified,exists_or,or_comm]

def occ (k : Fin n) (cs : List (Finset (Fin n))) : ℝ :=
  ((cs.filter (fun C => decide (k ∈ C))).length : ℝ)

private theorem occ_cons (k : Fin n) (C : Finset (Fin n)) (cs : List (Finset (Fin n))) :
    occ k (C::cs) = (if k ∈ C then 1 else 0) + occ k cs := by
  by_cases e : k ∈ C <;> simp [occ,e,add_comm]

theorem protocol_props (σ : List (Finset (Fin n)) → Option (Fin n)) :
    (protocol2 σ).Valid ∧ (protocol2 σ).Deterministic ∧ (protocol2 σ).Exploitative := by
  classical
  have hp (h : Hist n) (C : Finset (Fin n)) :
      ∃ a, protocol2 σ h C = PMF.pure a ∧ (∀ k, a = some k → k ∈ C) ∧
        ((identified h ∩ C).Nonempty → ∃ k ∈ identified h ∩ C, a = some k) := by
    unfold protocol2
    split
    · split
      · rename_i e
        exact ⟨_,rfl,fun _ h => Option.some.inj h ▸ (Finset.mem_inter.mp (Finset.min'_mem _ e)).2,
          fun _ => ⟨_,Finset.min'_mem _ e,rfl⟩⟩
      · exact ⟨_,rfl,by simp,by intro ht; contradiction⟩
    · rename_i e
      have hn : ¬ (identified h ∩ C).Nonempty := fun t => e (t.mono Finset.inter_subset_left)
      cases hs : σ (h.map (fun e => e.1) ++ [C]) with
      | none => exact ⟨_,rfl,by simp,by intro ht; contradiction⟩
      | some k =>
        simp only at *
        by_cases hk : k ∈ C
        · simp only [hk,if_true]
          exact ⟨_,rfl,fun _ h => Option.some.inj h ▸ hk,by intro ht; contradiction⟩
        · simp only [hk,if_false]
          exact ⟨_,rfl,by simp,by intro ht; contradiction⟩
  refine ⟨?_,fun h C => ⟨_,(hp h C).choose_spec.1⟩,?_⟩
  · intro h C k hk
    obtain ⟨a,e,hl,_⟩ := hp h C
    rw [e] at hk
    exact hl k (by simpa [PMF.pure_apply,eq_comm] using hk)
  · intro h C hi b hb
    obtain ⟨a,e,_,hl⟩ := hp h C
    rw [e] at hb
    obtain ⟨k,hk,ha⟩ := hl hi
    exact ⟨k,hk,(show b = a by simpa [PMF.pure_apply] using hb).trans ha⟩

theorem known (σ : List (Finset (Fin n)) → Option (Fin n)) (k : Fin n)
    (cs : List (Finset (Fin n))) (h : Hist n) (e : identified h = {k}) :
    runReward (protocol2 σ) {k} cs h = occ k cs := by
  induction cs generalizing h with
  | nil => simp [runReward,occ]
  | cons C cs ih =>
    rw [occ_cons]
    by_cases hk : k ∈ C
    · have ha : protocol2 σ h C = PMF.pure (some k) := by simp [protocol2,e,hk]
      rw [pure_step ha]
      simp only [hit,Finset.mem_singleton,decide_true,if_true,hk]
      rw [ih _ (by simp [identified_step,e])]
    · have ha : protocol2 σ h C = PMF.pure none := by simp [protocol2,e,hk]
      rw [pure_step ha]
      simp only [hit,Bool.false_eq_true,if_false,hk]
      rw [ih _ (by simp [identified_step,e])]

end KCExploit

open KeychainProblem KeychainProblem.ScenarioGraph

namespace KCScore
variable {n : ℕ}
abbrev Advice (n : ℕ) := Prefix n → Option (Fin n)

def legal (σ : Advice n) (o : Prefix n) : Option (Fin n) :=
  (σ o).filter fun k => k ∈ o.getLastD ∅

def seen (σ : Advice n) (k : Fin n) (pre : Prefix n) : Prop :=
  ∃ o ∈ pre.inits, legal σ o = some k

def fresh (σ : Advice n) (k : Fin n) (o : Prefix n) : Prop :=
  legal σ o = some k ∧ ¬ seen σ k o.dropLast

private theorem seen_step (σ : Advice n) (k : Fin n) (pre : Prefix n) (C : Finset (Fin n)) :
    seen σ k (pre ++ [C]) ↔ seen σ k pre ∨ legal σ (pre ++ [C]) = some k := by
  unfold seen
  rw [List.inits_append]
  change (∃ o ∈ pre.inits ++ [pre ++ [C]], legal σ o = some k) ↔ _
  simp only [List.mem_append,List.mem_singleton]
  aesop

private theorem seen_mono {σ : Advice n} {k : Fin n} {u v : Prefix n}
    (h : u <+: v) : seen σ k u → seen σ k v := by
  rintro ⟨o,ho,he⟩
  exact ⟨o,(List.mem_inits _ _).2 (((List.mem_inits _ _).1 ho).trans h),he⟩

noncomputable def score (σ : Advice n) (k : Fin n) (pre cs : Prefix n) : ℝ := by
  classical
  exact ∑ t ∈ Finset.range cs.length, if fresh σ k (pre ++ cs.take (t+1))
    then ((cs.drop t).countP (fun C => decide (k ∈ C)) : ℝ) else 0

open scoped Classical in
private theorem score_cons (σ : Advice n) (k : Fin n) (pre : Prefix n) (C : Finset (Fin n)) (cs : Prefix n) :
    score σ k pre (C::cs) =
      (if fresh σ k (pre++[C]) then ((C::cs).countP (fun S => decide (k ∈ S)) : ℝ) else 0) +
      score σ k (pre++[C]) cs := by
  classical
  simp only [score,List.length_cons,Finset.sum_range_succ',List.take_succ_cons,List.take_zero,
    List.drop_zero,List.drop_succ_cons,List.append_assoc,List.singleton_append,add_comm _ (if _ then _ else _)]

private theorem score_of_seen (σ : Advice n) (k : Fin n) (pre cs : Prefix n) (hh : seen σ k pre) :
    score σ k pre cs = 0 := by
  induction cs generalizing pre with
  | nil => simp [score]
  | cons C cs ih =>
    rw [score_cons,ih _ ((seen_step ..).2 (Or.inl hh))]
    have hf : ¬fresh σ k (pre++[C]) := fun hf => hf.2 (by simpa using hh)
    simp [hf]

private theorem point_action (σ : Advice n) (h : Hist n) (C : Finset (Fin n)) (pre : Prefix n)
    (hi : identified h = ∅) (hp : h.map Prod.fst = pre) :
    protocol2 σ h C = PMF.pure (legal σ (pre++[C])) := by
  simp only [protocol2,hi,Finset.not_nonempty_empty,if_false,hp,legal,List.getLastD_concat]
  cases σ (pre++[C]) with
  | none => rfl
  | some k => by_cases h : k ∈ C <;> simp [h,Option.filter]

theorem reward_score (σ : Advice n) (k : Fin n) (pre cs : Prefix n) (h : Hist n)
    (hi : identified h = ∅) (hp : h.map Prod.fst = pre) (hs : ¬seen σ k pre) :
    runReward (protocol2 σ) {k} cs h = score σ k pre cs := by
  induction cs generalizing pre h with
  | nil => simp [runReward,score]
  | cons C cs ih =>
    rw [score_cons]
    let a := legal σ (pre++[C])
    have hpure := point_action σ h C pre hi hp
    rw [KCExploit.pure_step hpure]
    by_cases he : a = some k
    · have hf : fresh σ k (pre++[C]) := ⟨he,by simpa using hs⟩
      have hk : k ∈ C := by
        simpa [legal,Option.filter_eq_some_iff] using ((show (legal σ (pre++[C])) = some k from he) |> fun h => (Option.filter_eq_some_iff.mp h).2)
      rw [if_pos hf,score_of_seen _ _ _ _ ((seen_step ..).2 (Or.inr he))]
      change legal σ (pre++[C]) = some k at he
      rw [he]
      simp only [hit,Finset.mem_singleton,decide_true,if_true,add_zero]
      rw [KCExploit.known _ k _ _ (by simp [KCExploit.identified_step,hi])]
      simp [KCExploit.occ,List.countP_eq_length_filter,hk,add_comm]
    · have hf : ¬fresh σ k (pre++[C]) := fun hf => he hf.1
      have hhit : hit {k} a = false := by cases ea : a <;> simp_all [hit]
      rw [if_neg hf]
      change (if hit {k} a then _ else _) + runReward _ _ _ (h++[(C,a,hit {k} a)]) = _
      rw [hhit]
      simp only [Bool.false_eq_true,if_false,zero_add]
      exact ih _ _ (by simp [KCExploit.identified_step,hi]) (by simp [hp]) (by simpa [seen_step,he,a] using hs)

end KCScore

open KeychainProblem KeychainProblem.ScenarioGraph KCScore

namespace KCMatch

private theorem uniqueList {α : Type} [BEq α] [LawfulBEq α] (xs : List α) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups],uniqueList _⟩
termination_by xs.length
decreasing_by simp_wf; exact List.length_filter_le ..

theorem inject (I : ScenInst) : Function.Injective (observations I).get :=
  by
    have hn : (observations I).Nodup := uniqueList _
    exact fun _ _ => hn.get_inj_iff.mp

theorem valid (I : ScenInst) : (graph I).Valid := by
  intro i j
  let o := (observations I).get
  have spec (j : Fin (observations I).length) (t : Fin I.S.length) :
      t ∈ (graph I).T j ↔ o j <+: (I.S.get t).1.chains := by
    change t ∈ Finset.univ.filter _ ↔ _
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  by_cases h : o i <+: o j
  · exact Or.inr (Or.inl (Finset.inter_eq_right.mpr fun t ht => (spec i t).2 (h.trans ((spec j t).1 ht))))
  by_cases g : o j <+: o i
  · exact Or.inl (Finset.inter_eq_left.mpr fun t ht => (spec j t).2 (g.trans ((spec i t).1 ht)))
  · refine Or.inr (Or.inr (Finset.eq_empty_iff_forall_notMem.mpr fun t ht => ?_))
    obtain ⟨hi,hj⟩ := Finset.mem_inter.mp ht
    exact (List.prefix_or_prefix_of_prefix ((spec i t).1 hi) ((spec j t).1 hj)).elim h g

private theorem round_index (I : ScenInst) (e : Scenario I.n × ℚ) (he : e ∈ I.S)
    (t : ℕ) (ht : t < e.1.chains.length) : ∃ j, (observations I).get j = e.1.chains.take (t+1) := by
  apply List.mem_iff_get.mp
  rw [observations,List.mem_eraseDups,List.mem_flatMap]
  exact ⟨e,he,List.mem_map.mpr ⟨t,List.mem_range.mpr ht,rfl⟩⟩

theorem realized (I : ScenInst) (e : Scenario I.n × ℚ) (he : e ∈ I.S) (σ : Advice I.n) :
    runReward (protocol2 σ) {e.1.key} e.1.chains [] =
      ∑ j : Fin (observations I).length, @ite ℝ (fresh σ e.1.key ((observations I).get j))
        (Classical.propDecidable _) (contribution e.1 e.1.key ((observations I).get j) : ℝ) 0 := by
  classical
  rw [reward_score _ _ [] _ [] (by simp [identified]) rfl (by cases h : σ [] <;> simp [seen,legal,h,Option.filter])]
  let cs := e.1.chains
  let k := e.1.key
  let o := (observations I).get
  let f := fun t : ℕ => if fresh σ k (cs.take (t+1)) then
    ((cs.drop t).countP (fun C => decide (k ∈ C)) : ℝ) else 0
  let g := fun j => if fresh σ k (o j) then (contribution e.1 k (o j) : ℝ) else 0
  simp only [score,List.nil_append]
  change ∑ t ∈ Finset.range cs.length, f t = ∑ j, g j
  let idx := fun t (ht : t ∈ Finset.range cs.length) => (round_index I e he t (Finset.mem_range.mp ht)).choose
  have hidx t ht : o (idx t ht) = cs.take (t+1) := (round_index I e he t (Finset.mem_range.mp ht)).choose_spec
  have hl t (ht : t ∈ Finset.range cs.length) : (cs.take (t+1)).length = t+1 :=
    List.length_take_of_le (Finset.mem_range.mp ht)
  have equal t ht : f t = g (idx t ht) := by
    dsimp only [f,g]
    rw [hidx t ht]
    by_cases h : fresh σ k (cs.take (t+1))
    · have hm : k ∈ (cs.take (t+1)).getLastD ∅ := by simpa using (Option.filter_eq_some_iff.mp h.1).2
      have hn : cs.take (t+1) ≠ [] := fun he => by simpa [he] using hl t ht
      have hpre := List.take_prefix (t+1) cs
      rw [if_pos h,if_pos h]
      unfold contribution
      rw [if_pos (show k = e.1.key ∧ cs.take (t+1) ≠ [] ∧ cs.take (t+1) <+: cs ∧ k ∈ (cs.take (t+1)).getLastD ∅ from ⟨rfl,hn,hpre,hm⟩),hl t ht]
      rfl
    · simp [h]
  refine Finset.sum_bij_ne_zero (fun t ht _ => idx t ht) (fun _ _ _ => Finset.mem_univ _) ?_ ?_ (fun t ht _ => equal t ht)
  · intro a ha _ b hb _ eq
    have hlen := congrArg (fun j => (o j).length) eq
    change (o (idx a ha)).length = (o (idx b hb)).length at hlen
    rw [hidx a ha,hidx b hb,hl a ha,hl b hb] at hlen
    omega
  · intro j _ hj
    have hc : contribution e.1 k (o j) ≠ 0 := by intro h; simp [g,h] at hj
    have ok : k = e.1.key ∧ o j ≠ [] ∧ o j <+: cs ∧ k ∈ (o j).getLastD ∅ := by
      by_contra hn
      exact hc (if_neg hn)
    let t := (o j).length-1
    have hpos := List.length_pos_iff.mpr ok.2.1
    have hle := ok.2.2.1.length_le
    have ht : t ∈ Finset.range cs.length := Finset.mem_range.mpr (by dsimp [t]; omega)
    have et : t+1 = (o j).length := by dsimp [t]; omega
    have eq : idx t ht = j := inject I (by rw [← show o (idx t ht) = (observations I).get (idx t ht) from rfl,hidx t ht,et,← List.prefix_iff_eq_take.mp ok.2.2.1])
    exact ⟨t,ht,by rwa [equal t ht,eq],eq⟩

end KCMatch

open KeychainProblem KeychainProblem.ScenarioGraph KCScore

namespace KCMatch

noncomputable def edges (I : ScenInst) (σ : Advice I.n) :
    Finset (Fin I.n × Fin (observations I).length) := by
  classical
  exact Finset.univ.filter fun e => fresh σ e.1 ((observations I).get e.2)

private theorem comparable {n : ℕ} {k : Fin n} {σ : Advice n} {u v : Prefix n}
    (hu : fresh σ k u) (hv : fresh σ k v) (h : u <+: v) : u = v := by
  obtain ⟨l,rfl⟩ := h
  cases l with
  | nil => simp
  | cons x l =>
    exfalso
    apply hv.2
    exact ⟨u,(List.mem_inits _ _).2 (by rw [List.dropLast_append_cons]; exact List.prefix_append ..),hu.1⟩

theorem feasible (I : ScenInst) (σ : Advice I.n) : (graph I).IsLaminarMatching (edges I σ) := by
  classical
  have edge {e : Fin I.n × Fin (observations I).length} (he : e ∈ edges I σ) :
      fresh σ e.1 ((observations I).get e.2) := (Finset.mem_filter.mp he).2
  refine ⟨fun _ _ => rfl,?_,?_⟩
  · intro j
    apply Finset.card_le_one.mpr
    rintro ⟨k,i⟩ hi ⟨k',i'⟩ hi'
    have hx : (k,i) ∈ edges I σ ∧ i = j := Finset.mem_filter.mp hi
    have hy : (k',i') ∈ edges I σ ∧ i' = j := Finset.mem_filter.mp hi'
    obtain ⟨hx,rfl⟩ := hx
    obtain ⟨hy,eq⟩ := hy
    subst i'
    have hk := edge hx
    have hk' := edge hy
    exact Prod.ext (Option.some.inj (hk.1.symm.trans hk'.1)) rfl
  · intro k t
    apply Finset.card_le_one.mpr
    rintro ⟨i,j⟩ hj ⟨i',j'⟩ hj'
    have hx : (i,j) ∈ edges I σ ∧ i = k ∧ t ∈ (graph I).T j := Finset.mem_filter.mp hj
    have hy : (i',j') ∈ edges I σ ∧ i' = k ∧ t ∈ (graph I).T j' := Finset.mem_filter.mp hj'
    obtain ⟨hx,rfl,ht⟩ := hx
    obtain ⟨hy,eq,ht'⟩ := hy
    subst i'
    have hp : (observations I).get j <+: (I.S.get t).1.chains := (Finset.mem_filter.mp ht).2
    have hp' : (observations I).get j' <+: (I.S.get t).1.chains := (Finset.mem_filter.mp ht').2
    have h := edge hx
    have h' := edge hy
    rcases List.prefix_or_prefix_of_prefix hp hp' with he|he
    · exact Prod.ext rfl (inject I (comparable h h' he))
    · exact Prod.ext rfl (inject I (comparable h' h he).symm)

private theorem expand_weight (I : ScenInst) (M : Finset (Fin I.n × Fin (observations I).length)) :
    (graph I).weight M =
      (I.S.map (fun e => (e.2 : ℝ) * ∑ edge ∈ M, (contribution e.1 edge.1 ((observations I).get edge.2) : ℝ))).sum := by
  classical
  unfold MWLMInst.weight graph
  simp only [Rat.cast_list_sum,List.map_map,Function.comp_apply,Rat.cast_mul,Rat.cast_natCast]
  generalize I.S = L
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib] at *
    rw [ih,Finset.mul_sum]
    simp only [Function.comp_apply,Rat.cast_mul,Rat.cast_natCast]

private theorem one_key (I : ScenInst) (s : Scenario I.n) (σ : Advice I.n) :
    ∑ e ∈ edges I σ, (contribution s e.1 ((observations I).get e.2) : ℝ) =
      ∑ j : Fin (observations I).length, @ite ℝ (fresh σ s.key ((observations I).get j))
        (Classical.propDecidable _) (contribution s s.key ((observations I).get j) : ℝ) 0 := by
  classical
  rw [edges, Finset.sum_filter]
  rw [← Finset.univ_product_univ,Finset.sum_product,Finset.sum_eq_single s.key]
  · intro b _ h
    apply Finset.sum_eq_zero
    intro j _
    simp [contribution,h]
  · simp

theorem edge_weight (I : ScenInst) (σ : Advice I.n) :
    (graph I).weight (edges I σ) = scenReward I (protocol2 σ) := by
  rw [expand_weight,scenReward]
  congr 1
  apply List.map_congr_left
  intro e he
  rw [one_key,realized I e he σ]

end KCMatch

open KeychainProblem KeychainProblem.ScenarioGraph KCScore

namespace KCMatch
variable {I : ScenInst}
abbrev Edge (I : ScenInst) := Fin I.n × Fin (observations I).length

private theorem left_unique {J : MWLMInst} {M : Finset (Fin J.a × Fin J.b)} (hm : J.IsLaminarMatching M)
    {k : Fin J.a} {i j : Fin J.b} {t : Fin J.c} (hi : (k,i) ∈ M) (hj : (k,j) ∈ M)
    (hti : t ∈ J.T i) (htj : t ∈ J.T j) : i = j :=
  congrArg Prod.snd (Finset.card_le_one.mp (hm.2.2 k t) _ (Finset.mem_filter.mpr ⟨hi,rfl,hti⟩) _
    (Finset.mem_filter.mpr ⟨hj,rfl,htj⟩))

private theorem right_unique {M : Finset (Edge I)} (hM : (graph I).IsLaminarMatching M)
    {k l : Fin I.n} {j : Fin (observations I).length} (h : (k,j) ∈ M) (h' : (l,j) ∈ M) : k = l :=
  by
    have bound : (M.filter (fun e => e.2 = j)).card ≤ 1 := hM.2.1 j
    exact congrArg Prod.fst (Finset.card_le_one.mp bound _ (Finset.mem_filter.mpr ⟨h,rfl⟩) _
      (Finset.mem_filter.mpr ⟨h',rfl⟩))

private theorem table_mem (M : Finset (Edge I)) (o : Prefix I.n) (a : Option (Fin I.n)) :
    (o,a) ∈ table I M ↔ ∃ k j, (k,j) ∈ M ∧ (observations I).get j = o ∧ some k = a := by
  simp only [table,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map,List.mem_filter,
    decide_eq_true_eq,Prod.mk.injEq]

private theorem lookup {M : Finset (Edge I)} (hM : (graph I).IsLaminarMatching M)
    (o : Prefix I.n) (k : Fin I.n) :
    tablePolicy (table I M) o = some k ↔ ∃ j, (k,j) ∈ M ∧ (observations I).get j = o := by
  unfold tablePolicy
  cases hf : (table I M).find? (fun e => decide (e.1 = o)) with
  | none =>
    simp only [reduceCtorEq,false_iff,not_exists]
    rintro j ⟨hj,rfl⟩
    have ht := (table_mem M _ _).2 ⟨k,j,hj,rfl,rfl⟩
    exact (List.find?_eq_none.mp hf _ ht) (by simp)
  | some e =>
    obtain ⟨p,a⟩ := e
    have ep : p = o := by simpa using List.find?_some hf
    subst p
    obtain ⟨l,i,hi,ei,rfl⟩ := (table_mem M _ _).1 (List.mem_of_find?_eq_some hf)
    constructor
    · intro ek
      cases Option.some.inj ek
      exact ⟨i,hi,ei⟩
    · rintro ⟨j,hj,ej⟩
      have := inject I (ei.trans ej.symm)
      subst j
      rw [right_unique hM hi hj]

private theorem occurs (I : ScenInst) (j : Fin (observations I).length) :
    (observations I).get j ≠ [] ∧ ∃ t, (observations I).get j <+: (I.S.get t).1.chains := by
  suffices aux : ∀ o ∈ observations I, o ≠ [] ∧ ∃ t, o <+: (I.S.get t).1.chains from
    aux _ (List.get_mem _ _)
  intro o hm
  rw [observations,List.mem_eraseDups,List.mem_flatMap] at hm
  obtain ⟨e,he,hm⟩ := hm
  obtain ⟨t,ht,et⟩ := List.mem_map.mp hm
  obtain ⟨s,rfl⟩ := List.mem_iff_get.mp he
  change ((I.S.get s).1.chains.take (t+1)) = _ at et
  rw [← et]
  have ht' : t+1 ≤ (I.S.get s).1.chains.length := List.mem_range.mp ht
  refine ⟨fun hh => ?_,s,List.take_prefix ..⟩
  have hl := List.length_take_of_le ht'
  rw [hh] at hl
  simp at hl

theorem recovered {M : Finset (Edge I)} (hM : (graph I).IsLaminarMatching M) (k : Fin I.n) (j : Fin (observations I).length) :
    (k,j) ∈ edges I (tablePolicy (table I M)) ↔ (k,j) ∈ M ∧ k ∈ ((observations I).get j).getLastD ∅ := by
  classical
  let o := (observations I).get
  let σ := tablePolicy (table I M)
  change (k,j) ∈ Finset.univ.filter _ ↔ _
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  change fresh σ k (o j) ↔ _
  constructor
  · rintro ⟨hc,_⟩
    have hc := Option.filter_eq_some_iff.mp hc
    obtain ⟨i,hi,eq⟩ := (lookup hM _ _).1 hc.1
    exact ⟨(inject I eq) ▸ hi,by simpa [o] using hc.2⟩
  · rintro ⟨hj,hlegal⟩
    refine ⟨Option.filter_eq_some_iff.mpr ⟨(lookup hM _ _).2 ⟨j,hj,rfl⟩,by simpa [o] using hlegal⟩,?_⟩
    rintro ⟨v,hv,ha⟩
    obtain ⟨i,hi,ei⟩ := (lookup hM _ _).1 (Option.filter_eq_some_iff.mp ha).1
    obtain ⟨hne,t,ht⟩ := occurs I j
    have pref := (List.mem_inits _ _).mp hv
    have htj : t ∈ (graph I).T j := Finset.mem_filter.mpr ⟨by simp,ht⟩
    have hti : t ∈ (graph I).T i := Finset.mem_filter.mpr ⟨by simp,ei ▸ pref.trans ((List.dropLast_prefix _).trans ht)⟩
    have eij := left_unique hM hi hj hti htj
    subst i
    have hlt : (o j).dropLast.length < (o j).length := by
      have hpos := List.length_pos_iff.mpr hne
      simp [List.length_dropLast]; omega
    rw [← ei] at pref
    exact (Nat.not_le_of_gt hlt) pref.length_le

theorem back_weight {M : Finset (Edge I)} (hM : (graph I).IsLaminarMatching M) :
    (graph I).weight M = scenReward I (protocol2 (tablePolicy (table I M))) := by
  have cost0 (k : Fin I.n) (j : Fin (observations I).length) (h : k ∉ ((observations I).get j).getLastD ∅) :
      ((graph I).w k j : ℝ) = 0 := by
    have zero (s : Scenario I.n) : contribution s k ((observations I).get j) = 0 :=
      if_neg (fun hh => h hh.2.2.2)
    change (((I.S.map fun e => e.2 * (contribution e.1 k ((observations I).get j) : ℚ)).sum : ℚ) : ℝ) = 0
    have hmap : (fun e : Scenario I.n × ℚ => e.2 * (contribution e.1 k ((observations I).get j) : ℚ)) =
        fun _ => 0 := by funext e; rw [zero]; simp
    rw [hmap]
    simp
  rw [← edge_weight]
  change ∑ e ∈ M, (((graph I).w e.1 e.2 : ℚ) : ℝ) = ∑ e ∈ edges I _, (((graph I).w e.1 e.2 : ℚ) : ℝ)
  symm
  apply Finset.sum_subset
  · rintro ⟨k,j⟩ hj
    exact ((recovered hM k j).1 hj).1
  · rintro ⟨k,j⟩ hj hn
    have h : k ∉ ((observations I).get j).getLastD ∅ := fun hc => hn ((recovered hM k j).2 ⟨hj,hc⟩)
    exact cost0 k j h

end KCMatch


open KeychainProblem KeychainProblem.ScenarioGraph

theorem solution (I : ScenInst) (hI : I.Valid) :
    (graph I).Valid ∧ (graph I).opt = scenOPT I ∧
      ∀ M, (graph I).IsLaminarMatching M →
        (graph I).weight M = scenReward I (protocol2 (tablePolicy (table I M))) := by
  classical
  refine ⟨KCMatch.valid I,?_,fun _ h => KCMatch.back_weight h⟩
  let k := fun i : Fin I.S.length => (I.S.get i).1.key
  let cs := fun i : Fin I.S.length => (I.S.get i).1.chains
  let p := fun i : Fin I.S.length => ((I.S.get i).2 : ℝ)
  have hp (i) : 0 ≤ p i := by
    dsimp only [p]
    exact_mod_cast (hI.1 _ (List.get_mem I.S i)).le
  obtain ⟨σ,hσ,_,_,hm⟩ := protocol2_optimal k cs p hp
  have run (π : KPolicy I.n) : scenReward I π = ∑ i, p i * runReward π {k i} (cs i) [] := by
    unfold scenReward
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp) (fun i h h' => by simp [p,k,cs])
  have opt : IsGreatest {r : ℝ | ∃ π : KPolicy I.n, π.Valid ∧ scenReward I π = r}
      (scenReward I (protocol2 σ)) := by
    refine ⟨⟨_,hσ,rfl⟩,?_⟩
    rintro r ⟨π,hπ,rfl⟩
    simpa only [run] using hm π hπ
  have matching : IsGreatest {r : ℝ | ∃ M, (graph I).IsLaminarMatching M ∧ (graph I).weight M = r}
      (scenReward I (protocol2 σ)) := by
    refine ⟨⟨_,KCMatch.feasible I σ,KCMatch.edge_weight I σ⟩,?_⟩
    rintro r ⟨M,hM,rfl⟩
    rw [KCMatch.back_weight hM]
    exact opt.2 ⟨_,(KCExploit.protocol_props _).1,rfl⟩
  exact matching.csSup_eq.trans opt.csSup_eq.symm
