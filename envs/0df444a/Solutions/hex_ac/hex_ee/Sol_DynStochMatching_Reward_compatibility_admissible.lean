-- Prove2me | solution 1 for DynStochMatching.Reward.compatibility_admissible
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T15:13:46.069046+00:00
-- url     : https://prove2.me/submissions/87fec400-5b38-4258-a996-1299314d892f

import Mathlib
import Definitions.hex_ba.hex_8f.Def_DynStochMatching_Reward_Compatibility

open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
namespace DynAd
open DynStochMatching.Reward
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {n : ℕ} {D : Instance n} {x : Flow n} {ω : RandomSeeds}

def Good (ω : RandomSeeds) := ∀ i, 0 < ω i

lemma goodAE : ∀ᵐ ω ∂seedLaw, Good ω := by
  let : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  apply ae_all_iff.mpr
  intro i
  have h : seedLaw.map (fun ω => ω i) = expMeasure 1 :=
    Measure.infinitePi_map_eval (X:=fun _ : ℕ × ℕ => ℝ) (fun _ => expMeasure 1) _
  have h' : expMeasure 1 (Set.Iic 0) = 0 := by
    rw [expMeasure,gammaMeasure,withDensity_apply _ measurableSet_Iic]
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
    exact lintegral_exponentialPDF_of_nonpos le_rfl
  rw [←h,Measure.map_apply (measurable_pi_apply i) measurableSet_Iic] at h'
  rw [ae_iff]
  simp only [not_lt];exact h'

section
variable {m : MeasurableSpace RandomSeeds} {S : Set RandomSeeds} {α β : Type}
def Known (m : MeasurableSpace RandomSeeds) (S : Set RandomSeeds) (f : RandomSeeds → α) :=
  ∀ a, ∃ U, @MeasurableSet _ m U ∧ ∀ ω ∈ S, ω ∈ U ↔ f ω = a

lemma Known.pull {f : RandomSeeds → α} {g : RandomSeeds → β}
    [Countable α] (h : Known m S f)
    (hg : ∀ ω ∈ S, ∀ η ∈ S, f ω=f η → g ω=g η) : Known m S g := by
  intro b
  choose U hU hU' using h
  refine ⟨⋃ a : {a | ∃ ω ∈ S, f ω=a ∧ g ω=b}, U a,
    @MeasurableSet.iUnion _ _ m _ _ (fun _ => hU _),?_⟩
  intro ω hω
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨⟨a,η,hη,ha,hb⟩,hw⟩
    exact (hg _ hω _ hη (((hU' _ _ hω).mp hw).trans ha.symm)).trans hb
  · intro hb
    exact ⟨⟨f ω,ω,hω,rfl,hb⟩,(hU' _ _ hω).mpr rfl⟩

lemma Known.pair {f : RandomSeeds → α} {g : RandomSeeds → β} (h : Known m S f) (hg : Known m S g) :
    Known m S (fun ω => (f ω,g ω)) := by
  rintro ⟨a,b⟩
  obtain ⟨A,hA,hA'⟩ := h a
  obtain ⟨B,hB,hB'⟩ := hg b
  refine ⟨A∩B,hA.inter hB,?_⟩
  intro ω hω;rw [Set.mem_inter_iff,hA' _ hω,hB' _ hω,Prod.mk.injEq]

lemma Known.vec {ι : Type} [Countable ι] {f : RandomSeeds → ι → α}
    (h : ∀ i, Known m S (fun ω => f ω i)) : Known m S f := by
  intro a
  choose U hU hU' using fun i => h i (a i)
  refine ⟨⋂ i, U i,@MeasurableSet.iInter _ _ m _ _ hU,?_⟩
  intro ω hω
  simp only [Set.mem_iInter,fun i => hU' i ω hω,funext_iff]

end




lemma merge_agree {f g : ℕ → ℕ → Bool} {p : ℕ → Prop}
    (h : ∀ i, p i → ∀ j, p j → f i j = g i j) (a b : List ℕ)
    (ha : ∀ i ∈ a, p i) (hb : ∀ i ∈ b, p i) :
    a.merge b f = a.merge b g := by
  induction a generalizing b with
  | nil => simp
  | cons i a ih =>
    induction b with
    | nil => simp
    | cons j b ih' =>
      rw [List.merge,List.merge.eq_def _ _ g,h i (ha _ (by simp)) j (hb _ (by simp))]
      dsimp only;split
      · rw [ih _ (fun k hk => ha k (by simp [hk])) hb]
      · rw [ih' (fun k hk => hb k (by simp [hk]))]

lemma sort_agree {f g : ℕ → ℕ → Bool} {p : ℕ → Prop}
    (h : ∀ i, p i → ∀ j, p j → f i j = g i j) (a : List ℕ)
    (ha : ∀ i ∈ a, p i) : a.mergeSort f = a.mergeSort g := by
  induction a, f using List.mergeSort.induct with
  | case1 | case2 => simp
  | case3 i j a f lr _ _ ih1 ih2 =>
    have hp : ∀ i ∈ lr.1.1 ++ lr.2.1, p i := by
      unfold lr; rw [List.MergeSort.Internal.splitInTwo_fst_append_splitInTwo_snd];exact ha
    have h1 : ∀ i ∈ lr.1.1, p i := fun i hi => hp _ (List.mem_append_left _ hi)
    have h2 : ∀ i ∈ lr.2.1, p i := fun i hi => hp _ (List.mem_append_right _ hi)
    rw [List.mergeSort,List.mergeSort.eq_def _ g]
    dsimp only
    rw [ih1 h h1,ih2 h h2]
    exact merge_agree h _ _ (fun i hi => h1 _ (List.mem_mergeSort.mp hi))
      (fun i hi => h2 _ (List.mem_mergeSort.mp hi))



section Feasible
lemma presentArrival (D : Instance n) (hω : Good ω) (k : ℕ)
    (hty : arrivalType D.toMarkedPoissonData ω k ≠ none) :
    present D ω (arrivalTime D.toMarkedPoissonData ω k) k := by
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp hty
  refine ⟨?_,le_rfl,i,hi,?_⟩
  · exact Finset.sum_nonneg fun q _ => div_nonneg (hω _).le (Finset.sum_nonneg fun j _ => (D.positive j).le)
  · unfold departureTime
    rw [hi]
    cases hl : D.lifetime i with
    | immediate => exact Or.inr ⟨rfl,rfl⟩
    | exponential r hr => dsimp only;rw [hl];exact Or.inl (lt_add_of_pos_right _ (div_pos (hω _) hr))

lemma greedySafe {k i : ℕ} {used : Finset ℕ} (hω : Good ω)
    (h : greedyPartner D x ω k used = some i) :
    i<k ∧ i ∉ used ∧ present D ω (arrivalTime D.toMarkedPoissonData ω k) i ∧
    present D ω (arrivalTime D.toMarkedPoissonData ω k) k := by
  unfold greedyPartner at h
  split at h
  · contradiction
  rename_i ha
  have hp := List.mem_filter.mp (List.mem_mergeSort.mp (List.mem_of_mem_head? (Option.mem_def.mpr h)))
  simp only [List.mem_range,decide_eq_true_eq] at hp
  refine ⟨hp.1,hp.2.1,hp.2.2.1,presentArrival _ hω _ ?_⟩
  intro hn
  exact ha (by simp [agentLabel,hn])

def valid (D : Instance n) (ω : RandomSeeds) (e : ℕ × ℕ) :=
  e.1 < e.2 ∧ present D ω (arrivalTime D.toMarkedPoissonData ω e.2) e.1 ∧
    present D ω (arrivalTime D.toMarkedPoissonData ω e.2) e.2

lemma historySafe (D : Instance n) (x : Flow n) (hω : Good ω) (k : ℕ) :
    (∀ e ∈ matchingHistory D x ω k, e.2 < k ∧ valid D ω e) ∧
    ∀ e ∈ matchingHistory D x ω k, ∀ f ∈ matchingHistory D x ω k, sharesAgent e f → e=f := by
  induction k with
  | zero => simp [matchingHistory]
  | succ k ih =>
    let old := matchingHistory D x ω k
    let used := old.image Prod.fst ∪ old.image Prod.snd
    cases he : greedyPartner D x ω k used with
    | none =>
      have hst : matchingHistory D x ω (k+1) = old := by
        rw [matchingHistory];change (match greedyPartner D x ω k used with
          | none => old | some m => insert (m,k) old) = _
        rw [he]
      rw [hst]
      exact ⟨fun e h => ⟨Nat.lt_succ_of_lt (ih.1 _ h).1,(ih.1 _ h).2⟩,ih.2⟩
    | some i =>
      obtain ⟨hi,hn,ha,hb⟩ := greedySafe hω he
      have hsep (e) (h : e ∈ old) : i ≠ e.1 ∧ i ≠ e.2 ∧ k ≠ e.1 ∧ k ≠ e.2 := by
        have hm := (ih.1 e h).1
        have hlt := (ih.1 e h).2.1
        exact ⟨fun h' => hn (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,h,h'.symm⟩)),
          fun h' => hn (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,h,h'.symm⟩)),by omega,by omega⟩
      have hst : matchingHistory D x ω (k+1) = insert (i,k) old := by
        rw [matchingHistory];change (match greedyPartner D x ω k used with
          | none => old | some m => insert (m,k) old) = _
        rw [he]
      rw [hst]
      simp only [Finset.mem_insert]
      constructor
      · rintro e (rfl|h)
        · exact ⟨Nat.lt_succ_self _,hi,ha,hb⟩
        exact ⟨Nat.lt_succ_of_lt (ih.1 _ h).1,(ih.1 _ h).2⟩
      · rintro e (rfl|h) f (rfl|h') hs
        · rfl
        · simp only [sharesAgent] at hs;have := hsep _ h';tauto
        · simp only [sharesAgent] at hs;have := hsep _ h;grind
        · exact ih.2 _ h _ h' hs


lemma historyMono (D : Instance n) (x : Flow n) (ω : RandomSeeds) :
    Monotone (matchingHistory D x ω) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [matchingHistory]
  split
  · exact le_rfl
  · exact Finset.subset_insert _ _

lemma feasible (D : Instance n) (x : Flow n) (hω : Good ω) :
    feasiblePath D (compatibilityPolicy D x) ω := by
  have h (e : ℕ × ℕ) (he : compatibilityPolicy D x e ω ≠ ⊤) :
      e ∈ matchingHistory D x ω (e.2+1) := by
    by_contra h
    exact he (by rw [compatibilityPolicy,if_neg h])
  constructor
  · intro e he
    have hv := ((historySafe D x hω _).1 _ (h e he)).2
    rw [compatibilityPolicy,if_pos (h e he),ENNReal.toReal_ofReal hv.2.1.1]
    exact hv
  · intro e f he hf hs
    exact (historySafe D x hω (max (e.2+1) (f.2+1))).2 _
      (historyMono D x ω (le_max_left _ _) (h e he)) _
      (historyMono D x ω (le_max_right _ _) (h f hf)) hs
end Feasible

section Info
variable {m : MeasurableSpace RandomSeeds} {S : Set RandomSeeds} {α β : Type}
def Read (m : MeasurableSpace RandomSeeds) (S : Set RandomSeeds) (f : RandomSeeds → ℝ) :=
  ∃ g, Measurable[m] g ∧ ∀ ω ∈ S, g ω = f ω
lemma Known.cond {h : RandomSeeds → Prop} (hh : Known m S h)
    {f g : RandomSeeds → α} (hf : Known m S f) (hg : Known m S g) :
    Known m S (fun ω => if h ω then f ω else g ω) := by
  intro a
  obtain ⟨U,hU,hU'⟩ := hh True
  obtain ⟨P,hP,hP'⟩ := hf a
  obtain ⟨Q,hQ,hQ'⟩ := hg a
  refine ⟨_,hU.ite hP hQ,?_⟩
  intro ω hω
  simp only [Set.ite,Set.mem_union,Set.mem_inter_iff,Set.mem_sdiff,hU' _ hω,eq_iff_iff,iff_true,hP' _ hω,hQ' _ hω]
  split <;> tauto
lemma Known.ofSet {p : RandomSeeds → Prop} {U : Set RandomSeeds}
    (hU : @MeasurableSet _ m U) (h : ∀ ω ∈ S, ω ∈ U ↔ p ω) : Known m S p := by
  intro a
  by_cases ha : a
  · exact ⟨_,hU,fun ω hω => by simp [ha,h _ hω]⟩
  · exact ⟨_,hU.compl,fun ω hω => by simp [ha,h _ hω]⟩
lemma Known.const (a : α) : Known m S (fun _ => a) := by
  intro b
  by_cases h : a=b
  · exact ⟨Set.univ,@MeasurableSet.univ _ m,fun _ _ => by simp [h]⟩
  · exact ⟨∅,@MeasurableSet.empty _ m,fun _ _ => by simp [h]⟩
lemma Read.lt {f g : RandomSeeds → ℝ} (hf : Read m S f) (hg : Read m S g) :
    Known m S (fun ω => f ω < g ω) := by
  obtain ⟨u,hu,hu'⟩ := hf
  obtain ⟨v,hv,hv'⟩ := hg
  exact Known.ofSet (measurableSet_lt hu hv) (fun ω hω => by simp [hu' _ hω,hv' _ hω])
lemma Read.const (a : ℝ) : Read m S (fun _ => a) := ⟨_,@measurable_const _ _ _ m a,fun _ _ => rfl⟩


lemma Known.branch {f : RandomSeeds → α} [Countable α] (h : Known m S f)
    {g : RandomSeeds → β} (h' : ∀ a : α, Known m (S ∩ {ω | f ω = a}) g) : Known m S g := by
  intro b
  choose U hU hU' using h
  choose V hV hV' using fun a => h' a b
  refine ⟨⋃ a, U a ∩ V a,@MeasurableSet.iUnion _ _ m _ _ (fun i => (hU i).inter (hV i)),?_⟩
  intro ω hω
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨a,hu,hv⟩
    exact (hV' a _ ⟨hω,(hU' a _ hω).mp hu⟩).mp hv
  · intro hg
    exact ⟨f ω,(hU' _ _ hω).mpr rfl,(hV' _ _ ⟨hω,rfl⟩).mpr hg⟩

lemma Known.congr {f g : RandomSeeds → α} (hf : Known m S f)
    (h : ∀ ω ∈ S, g ω=f ω) : Known m S g := by
  intro a; obtain ⟨U,hU,hU'⟩ := hf a
  exact ⟨U,hU,fun ω hω => by rw [hU' _ hω,h _ hω]⟩

lemma Read.subset {f : RandomSeeds → ℝ} (hf : Read m S f) {T : Set RandomSeeds}
    (h : T ⊆ S) : Read m T f := by
  obtain ⟨g,hg,hg'⟩ := hf
  exact ⟨g,hg,fun ω hω => hg' _ (h hω)⟩

lemma Read.toss {f : RandomSeeds → ℝ} (hf : Read m S f) :
    Read m S (fun ω => Real.exp (-f ω)) := by
  obtain ⟨g,hg,hg'⟩ := hf
  exact ⟨_,hg.neg.exp,fun ω hω => by simp only [Pi.neg_apply]; rw [hg' _ hω]⟩

lemma Known.cat {f : RandomSeeds → ℝ} (hf : Read m S f) (r : ℕ) (p : Fin r → ℝ) :
    Known m S (fun ω => categorical r p (f ω)) := by
  unfold categorical
  induction List.finRange r with
  | nil => exact Known.const none
  | cons i is ih =>
    let q := ∑ j ∈ Finset.univ.filter (fun j : Fin r => j ≤ i), p j
    apply Known.congr ((hf.lt (Read.const q)).cond (Known.const (some i)) ih)
    intro ω _
    rw [List.find?_cons]
    by_cases h : f ω < q <;> unfold q at h ⊢ <;> simp [h]

lemma Known.label (D : Instance n) (x : Flow n) (k : ℕ)
    (ht : Known m S (fun ω => arrivalType D.toMarkedPoissonData ω k))
    (hu : Read m S (fun ω => ω (k,3))) (hv : Read m S (fun ω => ω (k,4))) :
    Known m S (fun ω => agentLabel D x ω k) := by
  apply ht.branch
  intro a
  let T := S ∩ {ω | arrivalType D.toMarkedPoissonData ω k = a}
  have hs : T ⊆ S := Set.inter_subset_left
  cases a with
  | none =>
    apply Known.congr (Known.const .isolated)
    intro ω hω
    rw [agentLabel,hω.2]
  | some i =>
    have hl := (hu.subset hs).toss.lt (Read.const (passiveRate x i / D.arrivalRate i))
    have hr := Known.cat (hv.subset hs).toss (support x i).length
      (fun l => decomposition D x i l.val / activeMass D x i)
    apply (hl.pair hr).pull
    rintro ω hω η hη h
    rw [Prod.mk.injEq] at h
    unfold agentLabel;rw [hω.2,hη.2];simp only [labelVertex,h.1,h.2]


lemma Known.present (D : Instance n) (j k : ℕ)
    (ht : Known m S (fun ω => arrivalType D.toMarkedPoissonData ω j))
    (hj : Read m S (fun ω => arrivalTime D.toMarkedPoissonData ω j))
    (hk : Read m S (fun ω => arrivalTime D.toMarkedPoissonData ω k))
    (hd : Known m S (fun ω => arrivalTime D.toMarkedPoissonData ω k < departureTime D ω j)) :
    Known m S (fun ω => DynStochMatching.Reward.present D ω (arrivalTime D.toMarkedPoissonData ω k) j) := by
  apply (ht.pair ((hk.lt (Read.const 0)).pair ((hk.lt hj).pair ((hj.lt hk).pair hd)))).pull
  intro ω _ η _ hh
  simp only [Prod.mk.injEq] at hh
  unfold DynStochMatching.Reward.present
  simp only [←not_lt,le_antisymm_iff,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2]

lemma greedy_agree {η : RandomSeeds} {k : ℕ} {U : Finset ℕ}
    (ht : ∀ i ≤ k, arrivalType D.toMarkedPoissonData ω i=arrivalType D.toMarkedPoissonData η i)
    (hl : ∀ i ≤ k, agentLabel D x ω i=agentLabel D x η i)
    (hp : ∀ i ≤ k, DynStochMatching.Reward.present D ω (arrivalTime D.toMarkedPoissonData ω k) i =
      DynStochMatching.Reward.present D η (arrivalTime D.toMarkedPoissonData η k) i) :
    greedyPartner D x ω k U=greedyPartner D x η k U := by
  unfold greedyPartner
  rw [hl _ le_rfl]
  split
  · rfl
  dsimp only
  apply congrArg List.head?
  refine' Eq.trans ?_ (sort_agree (p:=fun i => i ≤ k) ?_ _ ?_)
  · apply congrArg (fun l => List.mergeSort l _)
    apply List.filter_congr
    intro i hi
    have hi' := (List.mem_range.mp hi).le
    simp only [hp _ hi',ht _ hi',ht _ le_rfl,hl _ hi']
  · intro i hi j hj
    simp only [pairReward,agentOrderKey,ht _ hi,ht _ hj,ht _ le_rfl,hl _ hi,hl _ hj]
    rfl
  · intro i hi
    exact (List.mem_range.mp (List.mem_filter.mp hi).1).le

instance vertexCount : Countable VertexLabel := by
  let f : VertexLabel → ℕ := fun l => match l with | .passive => 0 | .isolated => 1 | .active i => i+2
  exact Function.Injective.countable (f:=f) (by intro i j;cases i <;> cases j <;> simp [f])

lemma Known.history (D : Instance n) (x : Flow n) (k : ℕ)
    (ht : ∀ j < k, Known m S (fun ω => arrivalType D.toMarkedPoissonData ω j))
    (hl : ∀ j < k, Known m S (fun ω => agentLabel D x ω j))
    (hp : ∀ i < k, ∀ j ≤ i,
      Known m S (fun ω => DynStochMatching.Reward.present D ω (arrivalTime D.toMarkedPoissonData ω i) j)) :
    Known m S (fun ω => matchingHistory D x ω k) := by
  induction k with
  | zero => simpa only [matchingHistory] using (Known.const (m:=m) (S:=S) (∅ : Finset (ℕ × ℕ)))
  | succ k ih =>
    have hh := ih (fun j hj => ht j (by omega)) (fun j hj => hl j (by omega)) (fun i hi => hp i (by omega))
    have hv := Known.vec (m:=m) (S:=S) (f:=fun ω (j : Fin (k+1)) =>
      (arrivalType D.toMarkedPoissonData ω j,agentLabel D x ω j,
        DynStochMatching.Reward.present D ω (arrivalTime D.toMarkedPoissonData ω k) j))
      (fun j => (ht j j.isLt).pair ((hl j j.isLt).pair (hp k (by omega) j (Nat.le_of_lt_succ j.isLt))))
    apply (hh.pair hv).pull
    intro ω _ η _ he
    rw [Prod.mk.injEq] at he
    have e (j : ℕ) (hj : j≤k) := congrFun he.2 ⟨j,by omega⟩
    simp only [Prod.mk.injEq] at e
    simp only [matchingHistory,he.1]
    rw [greedy_agree (fun j hj => (e _ hj).1) (fun j hj => (e _ hj).2.1) (fun j hj => (e _ hj).2.2)]


end Info

section Raw
abbrev raw : MeasurableSpace RandomSeeds := inferInstance

lemma readArrival (D : Instance n) (k : ℕ) :
    Measurable (fun ω => arrivalTime D.toMarkedPoissonData ω k) := by
  unfold arrivalTime
  fun_prop

lemma readType (D : Instance n) (k : ℕ) :
    Known raw Set.univ (fun ω => arrivalType D.toMarkedPoissonData ω k) :=
  Known.cat (Read.toss (f:=fun ω => ω (k,1)) ⟨_,measurable_pi_apply _,fun _ _ => rfl⟩) _ _

lemma readPast (D : Instance n) (j k : ℕ) :
    Known raw Set.univ (fun ω => arrivalTime D.toMarkedPoissonData ω k < departureTime D ω j) := by
  apply (readType D j).branch
  intro a
  let f := fun ω : RandomSeeds => arrivalTime D.toMarkedPoissonData ω j +
    match a with | some i => lifetimeDuration (D.lifetime i) (ω (j,2)) | none => 0
  have hf : Measurable f := by
    unfold f
    apply Measurable.add (readArrival _ _)
    cases a with
    | none => exact measurable_const
    | some i =>
      dsimp only
      unfold lifetimeDuration
      cases D.lifetime i with
      | immediate => exact measurable_const
      | exponential r hr => exact (measurable_pi_apply _).div_const _
  apply Known.ofSet (measurableSet_lt (readArrival D k) hf)
  intro ω hω
  simp only [Set.mem_ofPred_eq,f,departureTime]
  rw [hω.2];rfl

lemma measurablePolicy (D : Instance n) (x : Flow n) (e : ℕ × ℕ) :
    Measurable (compatibilityPolicy D x e) := by
  have ha (k : ℕ) : Read raw Set.univ (fun ω => arrivalTime D.toMarkedPoissonData ω k) :=
    ⟨_,readArrival _ _,fun _ _ => rfl⟩
  have hu (k : ℕ × ℕ) : Read raw Set.univ (fun ω => ω k) :=
    ⟨_,measurable_pi_apply _,fun _ _ => rfl⟩
  have hh := Known.history D x (e.2+1) (fun j _ => readType D j)
    (fun j _ => Known.label D x j (readType D j) (hu _) (hu _))
    (fun i _ j _ => Known.present D j i (readType D j) (ha j) (ha i) (readPast D j i))
  obtain ⟨U,hU,hU'⟩ := (hh.pull (g:=fun ω => e ∈ matchingHistory D x ω (e.2+1))
    (by intro ω _ η _ h; rw [h])) True
  have he : U={ω | e ∈ matchingHistory D x ω (e.2+1)} := by
    ext ω;rw [hU' _ (Set.mem_univ _)];simp
  rw [he] at hU
  exact Measurable.ite hU (readArrival D e.2).ennreal_ofReal measurable_const
end Raw

section Reveal
variable (D : Instance n) (t : ℝ) (k : ℕ)
def occurred : Set RandomSeeds :=
  {ω | arrivalTime D.toMarkedPoissonData ω k ≤ t}
def domain : Set RandomSeeds := {ω | Good ω} ∩ occurred D t k

lemma observed : Measurable[observableSpace D t] (observation D t) := by
  rw [measurable_iff_comap_le]
  exact le_rfl



lemma earlier {j : ℕ} (hj : j ≤ k) (hω : ω ∈ domain D t k) :
    arrivalTime D.toMarkedPoissonData ω j ≤ t := by
  apply le_trans _ hω.2
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hj))
    (fun i _ _ => div_nonneg (hω.1 _).le (Finset.sum_nonneg fun l _ => (D.positive l).le))

lemma occurred_meas : @MeasurableSet _ (observableSpace D t) (occurred D t k) := by
  let : MeasurableSpace RandomSeeds := observableSpace D t
  have h := ((observed D t).fst.eval (a:=k)).fst
  have he : occurred D t k = {ω | ((observation D t ω).1 k).1=true} := by
    ext ω
    simp only [occurred,Set.mem_ofPred_eq,observation]
    split <;> simp_all
  rw [he]
  exact h (measurableSet_singleton _)

lemma obsArrival {j : ℕ} (hj : j ≤ k) :
    Read (observableSpace D t) (domain D t k) (fun ω => arrivalTime D.toMarkedPoissonData ω j) := by
  let : MeasurableSpace RandomSeeds := observableSpace D t
  refine ⟨_,((observed D t).fst.eval (a:=j)).snd.fst,?_⟩
  intro ω hω
  simp only [observation,if_pos (earlier D t k hj hω)]

lemma obsType {j : ℕ} (hj : j ≤ k) :
    Known (observableSpace D t) (domain D t k) (fun ω => arrivalType D.toMarkedPoissonData ω j) := by
  let : MeasurableSpace RandomSeeds := observableSpace D t
  let code := fun a : Option (Fin n) => (a.map Fin.val).getD n
  have hinj : Function.Injective code := by
    intro a b
    cases a <;> cases b <;> simp [code] <;> omega
  intro a
  refine ⟨_,((observed D t).fst.eval (a:=j)).snd.snd (measurableSet_singleton (code a)),?_⟩
  intro ω hω
  simp only [Set.mem_preimage,Set.mem_singleton_iff,observation,if_pos (earlier D t k hj hω)]
  exact hinj.eq_iff

lemma obsPast {i : ℕ} (hi : i ≤ k) (j : ℕ) :
    Known (observableSpace D t) (domain D t k)
      (fun ω => arrivalTime D.toMarkedPoissonData ω i < departureTime D ω j) := by
  obtain ⟨f,hf,hf'⟩ := obsArrival D t k hi
  let : MeasurableSpace RandomSeeds := observableSpace D t
  have hg := (observed D t).snd.fst.eval (a:=j)
  apply Known.ofSet ((hg.fst (measurableSet_singleton false)).union (measurableSet_lt hf hg.snd))
  intro ω hω
  simp only [Set.mem_union,Set.mem_preimage,Set.mem_singleton_iff,Set.mem_ofPred_eq,hf' _ hω,observation]
  split
  · simp
  · rename_i h
    simp [lt_of_le_of_lt (earlier D t k hi hω) (not_le.mp h)]

lemma obsCoin (j r : ℕ) :
    Read (observableSpace D t) (domain D t k) (fun ω => ω (j,r+3)) := by
  let : MeasurableSpace RandomSeeds := observableSpace D t
  exact ⟨_,(observed D t).snd.snd.eval (a:=(j,r)),fun _ _ => rfl⟩

lemma obsHistory (x : Flow n) : Known (observableSpace D t) (domain D t k)
    (fun ω => matchingHistory D x ω (k+1)) :=
  Known.history D x (k+1) (fun j hj => obsType D t k (Nat.le_of_lt_succ hj))
    (fun j hj => Known.label D x j (obsType D t k (Nat.le_of_lt_succ hj))
      (obsCoin D t k j 0) (obsCoin D t k j 1))
    (fun i hi j hj => Known.present D j i (obsType D t k (by omega)) (obsArrival D t k (by omega))
      (obsArrival D t k (by omega)) (obsPast D t k (by omega) j))



lemma stopped (x : Flow n) (e : ℕ × ℕ) (ht : 0 ≤ t) :
    ∃ A : Set RandomSeeds, @MeasurableSet RandomSeeds (observableSpace D t) A ∧
      ∀ᵐ ω ∂seedLaw, ω ∈ A ↔ compatibilityPolicy D x e ω ≤ ENNReal.ofReal t := by
  obtain ⟨U,hU,hU'⟩ := ((obsHistory D t e.2 x).pull
    (g:=fun ω => e ∈ matchingHistory D x ω (e.2+1)) (by intro ω _ η _ h;rw [h])) True
  have hA := (occurred_meas D t e.2).inter hU
  refine ⟨_,hA,?_⟩
  filter_upwards [goodAE] with ω hω
  rw [Set.mem_inter_iff,compatibilityPolicy]
  by_cases h : ω ∈ occurred D t e.2
  · rw [hU' ω ⟨hω,h⟩]
    split <;> simp_all only [eq_iff_iff,iff_true,true_and,and_false,
      ENNReal.ofReal_le_ofReal_iff ht,occurred,Set.mem_ofPred_eq,ENNReal.ofReal_ne_top,
      top_le_iff]
  · have h₀ : ¬ arrivalTime D.toMarkedPoissonData ω e.2 ≤ t := h
    split <;> simp [h,ENNReal.ofReal_le_ofReal_iff ht,h₀]

end Reveal
end DynAd
open DynStochMatching.Reward
theorem solution {n : ℕ} (D : Instance n) (x : Flow n) :
    admissible D (compatibilityPolicy D x) := by
  exact ⟨DynAd.measurablePolicy D x,fun e t ht => DynAd.stopped D t x e ht,
    DynAd.goodAE.mono (fun _ h => DynAd.feasible D x h)⟩

