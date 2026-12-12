-- Prove2me | solution 1 for ProphetMatchingEFGT.edge_arrival_prophet_inequality
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T13:58:17.579916+00:00
-- url     : https://prove2.me/submissions/17363d5e-6033-4272-a268-163484d1a7fc

import Mathlib
import Theorems.hex_a4.hex_56.Thm_ProphetMatchingEFGT_lemma_5_2
import Definitions.hex_da.hex_60.Def_ProphetMatchingEFGT_EdgeArrival
import Theorems.hex_98.hex_c1.Thm_ProphetMatchingEFGT_xopt_mem_FM

open MeasureTheory ProphetMatchingEFGT
namespace ProphetAuxOpt

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma choose_best {E : Type*} [DecidableEq E] (s : Finset (Finset E)) :
    ∃ o : (E → ℝ) → Finset E,
      (∀ w, o w ∈ insert ∅ s) ∧
      (∀ w, ∀ M ∈ insert ∅ s, setWeight w M ≤ setWeight w (o w)) ∧
      (∀ M, MeasurableSet {w | o w = M}) ∧
      Measurable (fun w => setWeight w (o w)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => ∅, by simp, by simp, ?_, ?_⟩
    · intro M
      by_cases h : (∅ : Finset E) = M <;> simp [h]
    · simp [setWeight]
  | insert a s _ ih =>
    obtain ⟨o,hm,hmax,hmeas,hw⟩ := ih
    let P := fun w => setWeight w (o w) ≤ setWeight w a
    have ha : Measurable (fun w : E → ℝ => setWeight w a) := by
      unfold setWeight
      fun_prop
    have hp : MeasurableSet {w | P w} := measurableSet_le hw ha
    rw [Finset.insert_comm]
    refine ⟨fun w => if P w then a else o w, ?_, ?_, ?_, ?_⟩
    · intro w
      dsimp only
      split <;> simp [hm w]
    · intro w M hM
      dsimp only
      rcases Finset.mem_insert.mp hM with rfl|h
      · split
        · exact le_rfl
        next hn => exact (not_le.mp hn).le
      · split
        next hy => exact (hmax w M h).trans hy
        · exact hmax w M h
    · intro M
      have h : MeasurableSet { _w : E → ℝ | a = M } := by
        by_cases h : a = M <;> simp [h]
      convert hp.ite h (hmeas M) using 1
      ext w
      by_cases hh : P w <;> simp [Set.ite, hh]
    · simp_rw [apply_ite (setWeight _)]
      exact Measurable.ite hp ha hw

lemma opt_exists : ∃ opt : (Edge G → ℝ) → Finset (Edge G),
    IsOPT (matchingFamily G) opt := by
  classical
  obtain ⟨o,hm,hmax,hmeas,_⟩ := choose_best (matchings G)
  have heq : ∀ M, M ∈ insert ∅ (matchings G) ↔ M ∈ matchingFamily G := by
    have h : (∅ : Finset (Edge G)) ∈ matchings G := by simp [matchings, IsMatching]
    intro M
    rw [Finset.insert_eq_of_mem h]
    simp [matchings, matchingFamily]
  exact ⟨o,hmeas,fun w => (heq _).mp (hm w),fun w M h => hmax w M ((heq _).mpr h)⟩

omit [DecidableEq V] in
lemma chosen_meas {opt : (Edge G → ℝ) → Finset (Edge G)}
    (h : IsOPT (matchingFamily G) opt) (e : Edge G) : MeasurableSet {w | e ∈ opt w} := by
  classical
  have hset : {w | e ∈ opt w} =
      ⋃ M : Finset (Edge G), ⋃ _ : e ∈ M, {w | opt w = M} := by
    ext w
    simp
  rw [hset]
  exact MeasurableSet.iUnion fun M => MeasurableSet.iUnion fun _ => h.measurableSet_eq M

lemma chosen_weight {opt : (Edge G → ℝ) → Finset (Edge G)}
    (h : IsOPT (matchingFamily G) opt) (w : Edge G → ℝ) :
    optWeight G w = ∑ e : Edge G, Set.indicator {u | e ∈ opt u} (fun u => u e) w := by
  classical
  have hm : ∀ M, M ∈ matchings G ↔ M ∈ matchingFamily G := by
    intro M
    simp [matchings, matchingFamily]
  have hval : optWeight G w = weightOf w (opt w) :=
    le_antisymm (Finset.sup'_le _ _ (fun M hM => h.le w M ((hm _).mp hM)))
      (Finset.le_sup' (weightOf w) ((hm _).mpr (h.mem w)))
  rw [hval, weightOf]
  simp [Set.indicator]

lemma split_one {E : Type*} [Fintype E] [DecidableEq E] (F : E → Measure ℝ)
    [∀ i, IsProbabilityMeasure (F i)] (i : E) :
    ∃ f : ℝ × ({j : E // j ≠ i} → ℝ) ≃ᵐ (E → ℝ),
      MeasurePreserving f ((F i).prod (Measure.pi (fun j : {j : E // j ≠ i} => F j))) (Measure.pi F) ∧
      ∀ p, f p i = p.1 := by
  let _ : Fintype {j : E // j = i} := Subtype.fintype (fun j : E => j = i)
  let _ : Unique {j : E // j = i} :=
    ⟨⟨⟨i,rfl⟩⟩,fun j => Subtype.ext j.property⟩
  let a := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : E => ℝ) (fun j => j = i)
  let b := MeasurableEquiv.piUnique (fun _ : {j : E // j = i} => ℝ)
  let c := b.prodCongr (MeasurableEquiv.refl ({j : E // j ≠ i} → ℝ))
  let e := a.trans c
  have ha := measurePreserving_piEquivPiSubtypeProd F (fun j => j = i)
  have hb := measurePreserving_piUnique (fun j : {j : E // j = i} => F j)
  have hc := hb.prod (MeasurePreserving.id (Measure.pi (fun j : {j : E // j ≠ i} => F j)))
  refine ⟨e.symm, MeasurePreserving.symm e (hc.comp ha), ?_⟩
  intro p
  exact congrArg Prod.fst (e.apply_symm_apply p)

lemma conditional_rule {E : Type*} [Fintype E] [DecidableEq E] (F : E → Measure ℝ)
    [∀ i, IsProbabilityMeasure (F i)] (i : E) (s : Set (E → ℝ)) (hs : MeasurableSet s)
    (hF : Integrable (fun t : ℝ => t) (F i)) :
    ∃ q : ℝ → ℝ, Measurable q ∧ (∀ t, 0 ≤ q t) ∧ (∀ t, q t ≤ 1) ∧
      (∫ t, q t ∂(F i)) = (Measure.pi F).real s ∧
      (∫ t, t * q t ∂(F i)) = ∫ w, s.indicator (fun u => u i) w ∂(Measure.pi F) := by
  classical
  let ν := Measure.pi (fun j : {j : E // j ≠ i} => F j)
  obtain ⟨f,hf,hi⟩ := split_one F i
  let b : ℝ × ({j : E // j ≠ i} → ℝ) → ℝ := fun p => s.indicator 1 (f p)
  let q : ℝ → ℝ := fun t => ∫ z, b (t,z) ∂ν
  have hb : Measurable b :=
    (measurable_const.indicator hs : Measurable (s.indicator (1 : (E → ℝ) → ℝ))).comp f.measurable
  have hp (t : ℝ) : q t = ν.real {z | f (t,z) ∈ s} := by
    have hh : MeasurableSet {z | f (t,z) ∈ s} :=
      hs.preimage (show Measurable (fun z => f (t,z)) by fun_prop)
    rw [← integral_indicator_one hh]
    rfl
  refine ⟨q, hb.stronglyMeasurable.integral_prod_right'.measurable, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [hp]
    exact ENNReal.toReal_nonneg
  · intro t
    rw [hp]
    exact (measureReal_mono (Set.subset_univ _)).trans (by simp)
  · have hi1 : Integrable (s.indicator (1 : (E → ℝ) → ℝ)) (Measure.pi F) :=
      (integrable_const (1:ℝ)).indicator hs
    have hb1 : Integrable b ((F i).prod ν) := (hf.integrable_comp hi1.aestronglyMeasurable).mpr hi1
    unfold q
    rw [← integral_prod b hb1, ← integral_indicator_one hs]
    exact hf.integral_comp' (s.indicator 1)
  · have hi2 : Integrable (s.indicator (fun u => u i)) (Measure.pi F) :=
      ((measurePreserving_eval F i).integrable_comp hF.aestronglyMeasurable |>.mpr hF).indicator hs
    rw [← hf.integral_comp' (s.indicator (fun u => u i))]
    rw [integral_prod (fun p => s.indicator (fun u => u i) (f p)) ((hf.integrable_comp hi2.aestronglyMeasurable).mpr hi2)]
    apply integral_congr_ae
    filter_upwards with t
    unfold q
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    simp [b, Set.indicator, hi]

end
end ProphetAuxOpt

theorem prophetOpt {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (F : Edge G → Measure ℝ) [∀ e, IsProbabilityMeasure (F e)]
    (hF : ∀ e, Integrable (fun t : ℝ => t) (F e)) :
    ∃ q : ExAnteRule G F, q.value = optValue G F := by
  classical
  obtain ⟨opt,hopt⟩ := ProphetAuxOpt.opt_exists G
  let s := fun e : Edge G => {w | e ∈ opt w}
  have hm (e : Edge G) : MeasurableSet (s e) := ProphetAuxOpt.chosen_meas G hopt e
  choose q hq using fun e => ProphetAuxOpt.conditional_rule F e (s e) (hm e) (hF e)
  have hfm : InFM G (fun e => ∫ t, q e t ∂F e) := by
    have he : (fun e => ∫ t, q e t ∂F e) = fun e => (Measure.pi F).real (s e) :=
      funext fun e => (hq e).2.2.2.1
    rw [he]
    exact xopt_mem_FM G F opt hopt
  refine ⟨⟨q, fun e => (hq e).1, fun e => (hq e).2.1, fun e => (hq e).2.2.1, hfm⟩, ?_⟩
  let f := fun e : Edge G => (s e).indicator (fun u => u e)
  have hi (e : Edge G) : Integrable (f e) (Measure.pi F) :=
    ((measurePreserving_eval F e).integrable_comp (hF e).aestronglyMeasurable
      |>.mpr (hF e)).indicator (hm e)
  have hw : optWeight G = fun w => ∑ e, f e w := funext (ProphetAuxOpt.chosen_weight G hopt)
  rw [ExAnteRule.value, optValue, hw, integral_finsetSum _ (fun e _ => hi e)]
  exact Finset.sum_congr rfl fun e _ => (hq e).2.2.2.2

open MeasureTheory ProphetMatchingEFGT Classical
namespace ProphetRun
noncomputable section

lemma pull {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A}
    {ν : Measure B} {f : A → B} (h : MeasurePreserving f μ ν)
    (g : B → ℝ) (hg : Measurable g) :
    (∫ a, g (f a) ∂μ) = ∫ b, g b ∂ν := by
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hg.aestronglyMeasurable]

lemma fresh {E : Type*} [Fintype E] [DecidableEq E] {A : Type*} [MeasurableSpace A]
    (D : E → Measure A) [∀ i, IsProbabilityMeasure (D i)] (e : E)
    (g : (E → A) → ℝ) (k : A → ℝ) (hg : Measurable g) (hk : Measurable k)
    (hi : ∀ x y, (∀ i, i ≠ e → x i = y i) → g x = g y) :
    (∫ x, g x * k (x e) ∂Measure.pi D) =
      (∫ x, g x ∂Measure.pi D) * ∫ a, k a ∂D e := by
  let f := fun i : E => if i = e then (@Prod.snd A A) else Prod.fst
  have h : ∀ i, MeasurePreserving (f i) ((D i).prod (D i)) (D i) := by
    intro i
    unfold f
    split
    · exact measurePreserving_snd
    · exact measurePreserving_fst
  have hp := (measurePreserving_pi _ _ h).comp (MeasurePreserving.symm _
    (measurePreserving_arrowProdEquivProdArrow A A E D D))
  rw [← pull hp (fun x => g x * k (x e)) (hg.mul (hk.comp (measurable_pi_apply e))),
      ← pull (measurePreserving_eval D e) k hk, ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with x
  change g (fun i => f i (x.1 i, x.2 i)) * k (f e (x.1 e,x.2 e)) = g x.1 * k (x.2 e)
  rw [hi _ x.1 (by intro i hi; simp [f, hi])]
  simp [f]

def U : Measure ℝ := volume.restrict (Set.Ico 0 1)
instance : IsProbabilityMeasure U := ⟨by simp [U]⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {F : Edge G → Measure ℝ} [∀ e, IsProbabilityMeasure (F e)] (q : ExAnteRule G F)
def c : ℝ := 337 / 1000

omit [∀ e, IsProbabilityMeasure (F e)] in
lemma lb (es : List (Edge G)) (hn : es.Nodup) (e : Edge G) (he : e ∉ es) :
    c ≤ unmatchedAt c q.marginal es e := by
  apply le_trans _ (lemma_5_2 c (by norm_num [c]) (by norm_num [c]) q.marginal
    q.marginal_mem es hn e he ?_)
  · norm_num [c]
  intro k
  have hn' : (es.take k ++ es.drop k).Nodup := by simpa
  rw [List.drop_eq_getElem_cons k.isLt, List.nodup_append] at hn'
  exact lb (es.take k) hn'.1 (es.get k) (fun hm =>
    hn'.2.2 _ hm _ List.mem_cons_self rfl)
termination_by es.length
decreasing_by simp

def rate (es : List (Edge G)) (e : Edge G) := c / unmatchedAt c q.marginal es e

def hit (es : List (Edge G)) (e : Edge G) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Set.Ico 0 (rate q es e * q.q e p.1)}

omit [∀ e, IsProbabilityMeasure (F e)] in
lemma mh (es : List (Edge G)) (e : Edge G) : MeasurableSet (hit q es e) :=
  (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (measurable_const.mul ((q.measurable e).comp measurable_fst)))

def D (F : Edge G → Measure ℝ) (e : Edge G) := (F e).prod U
instance (e : Edge G) : IsProbabilityMeasure (D F e) := by unfold D; infer_instance

def piece (es : List (Edge G)) (e : Edge G) (k : ℝ → ℝ) :=
  (hit q es e).indicator (fun z => k z.1)

lemma piece_int (es : List (Edge G)) (e : Edge G) {k : ℝ → ℝ} (hk : Integrable k (F e)) :
    Integrable (piece q es e k) (D F e) :=
  ((measurePreserving_fst.integrable_comp hk.1).mpr hk).indicator (mh q es e)

lemma piece_val (es : List (Edge G)) (hn : es.Nodup) (e : Edge G) (he : e ∉ es)
    {k : ℝ → ℝ} (hk : Integrable k (F e)) :
    (∫ z, piece q es e k z ∂D F e) = rate q es e * ∫ t, k t * q.q e t ∂F e := by
  have hp := lt_of_lt_of_le (show 0 < c by norm_num [c]) (lb q es hn e he)
  have h0 : 0 ≤ rate q es e := div_nonneg (by norm_num [c]) hp.le
  have h1 : rate q es e ≤ 1 := (div_le_one hp).mpr (lb q es hn e he)
  rw [show D F e = (F e).prod U from rfl, integral_prod _ (piece_int q es e hk),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  change (∫ u, (Set.Ico 0 (rate q es e * q.q e t)).indicator (fun _ => k t) u ∂U) = _
  have ht := mul_le_one₀ h1 (q.nonneg e t) (q.le_one e t)
  rw [integral_indicator_const _ measurableSet_Ico, U, measureReal_restrict_apply measurableSet_Ico,
    Set.inter_eq_self_of_subset_left (Set.Ico_subset_Ico_right ht), Real.volume_real_Ico,
    sub_zero, max_eq_left (mul_nonneg h0 (q.nonneg e t)), smul_eq_mul]
  ring

abbrev Ω (G : SimpleGraph V) [DecidableRel G.Adj] := Fin (Fintype.card (Edge G)) → ℝ
lemma choice_meas (n : ℕ) (es : List (Edge G)) (e : Edge G) :
    Measurable (fun p : (Fin n → ℝ) × ℝ × Ω G =>
      if (p.2.1,p.2.2 (Fintype.equivFin _ e)) ∈ hit q es e then true else false) := by
  let u := fun p : (Fin n → ℝ) × ℝ × Ω G => (p.2.1,p.2.2 (Fintype.equivFin _ e))
  have hu : Measurable u := measurable_snd.fst.prodMk
      ((measurable_pi_apply (Fintype.equivFin _ e)).comp measurable_snd.snd)
  exact Measurable.ite (p := fun x => u x ∈ hit q es e)
    ((mh q es e).preimage hu) measurable_const measurable_const

def policy : OnlinePolicy G where
  Ω := Ω G
  ρ := Measure.pi fun _ => U
  decide hist e t ω :=
    if (t, ω (Fintype.equivFin _ e)) ∈ hit q (hist.map Prod.fst) e then true else false
  measurable hist e := by
    simp only [List.map_ofFn]
    exact choice_meas q hist.length (List.ofFn hist.get) e

def coins (z : Edge G → ℝ × ℝ) : Ω G :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) (Fintype.equivFin _) (fun e => (z e).2)

omit [DecidableEq V] in
lemma coins_get (z : Edge G → ℝ × ℝ) (e : Edge G) :
    coins z (Fintype.equivFin _ e) = (z e).2 :=
  MeasurableEquiv.piCongrLeft_apply_apply _ _ _

def state (es : List (Edge G)) (z : Edge G → ℝ × ℝ) :=
  (policy q).runList es (fun e => (z e).1) (coins z)

def step (e : Edge G) (M : Finset (Edge G)) := if endsFree M e then insert e M else M

lemma snoc (es : List (Edge G)) (e : Edge G) (z : Edge G → ℝ × ℝ) :
    state q (es ++ [e]) z =
      if z e ∈ hit q es e then step e (state q es z) else state q es z := by
  let f := fun (st : List (Edge G × ℝ) × Finset (Edge G)) (i : Edge G) =>
    (st.1 ++ [(i, (z i).1)], if (policy q).decide st.1 i (z i).1 (coins z) = true ∧
      endsFree st.2 i then insert i st.2 else st.2)
  have hist : ((es.foldl f ([], ∅)).1.map Prod.fst) = es := by
    induction es using List.reverseRecOn with
    | nil => rfl
    | append_singleton l i ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      change ((l.foldl f ([], ∅)).1 ++ [(i,(z i).1)]).map Prod.fst = _
      rw [List.map_append, ih]
      rfl
  change ((es ++ [e]).foldl f ([],∅)).2 =
    if z e ∈ hit q es e then step e (es.foldl f ([],∅)).2 else (es.foldl f ([],∅)).2
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  let st := es.foldl f ([],∅)
  change (if (policy q).decide st.1 e (z e).1 (coins z) = true ∧ endsFree st.2 e
      then insert e st.2 else st.2) = _
  change st.1.map Prod.fst = es at hist
  simp only [policy, hist, coins_get, Prod.mk.eta]
  by_cases h : z e ∈ hit q es e <;> simp [h, step, st]

lemma agree (es : List (Edge G)) (z w : Edge G → ℝ × ℝ)
    (h : ∀ i ∈ es, z i = w i) : state q es z = state q es w := by
  induction es using List.reverseRecOn with
  | nil => rfl
  | append_singleton l i ih =>
    rw [snoc, snoc, h i (by simp), ih (fun j hj => h j (by simp [hj]))]

lemma support (es : List (Edge G)) (z : Edge G → ℝ × ℝ) :
    ∀ i ∈ state q es z, i ∈ es := by
  induction es using List.reverseRecOn with
  | nil => simp [state, OnlinePolicy.runList]
  | append_singleton l i ih =>
    intro j hj
    rw [snoc, step] at hj
    simp only [List.mem_append, List.mem_singleton]
    split_ifs at hj <;> grind

lemma tests (es : List (Edge G)) (g : Finset (Edge G) → ℝ) :
    Measurable (fun z => g (state q es z)) := by
  induction es using List.reverseRecOn generalizing g with
  | nil => simp [state, OnlinePolicy.runList]
  | append_singleton l i ih =>
    simp only [snoc, apply_ite g]
    exact Measurable.ite ((mh q l i).preimage (measurable_pi_apply i)) (ih (g ∘ step i)) (ih g)

lemma tests_int (es : List (Edge G)) (g : Finset (Edge G) → ℝ) :
    Integrable (fun z => g (state q es z)) (Measure.pi (D F)) := by
  obtain ⟨b,hb⟩ := Finite.bddAbove_range fun M => ‖g M‖
  exact Integrable.of_bound (tests q es g).aestronglyMeasurable b
    (Filter.Eventually.of_forall fun z => hb ⟨state q es z,rfl⟩)

lemma joint (es : List (Edge G)) (e : Edge G) (he : e ∉ es)
    (g : Finset (Edge G) → ℝ) (k : ℝ → ℝ) (hk : Measurable k) (hi : Integrable k (F e))
    (hn : es.Nodup) :
    Integrable (fun z => g (state q es z) * piece q es e k (z e)) (Measure.pi (D F)) ∧
    (∫ z, g (state q es z) * piece q es e k (z e) ∂Measure.pi (D F)) =
      (∫ z, g (state q es z) ∂Measure.pi (D F)) * (rate q es e * ∫ t, k t * q.q e t ∂F e) := by
  constructor
  · obtain ⟨b,hb⟩ := Finite.bddAbove_range fun M => ‖g M‖
    have h := piece_int q es e hi
    exact ((measurePreserving_eval (D F) e).integrable_comp h.1 |>.mpr h).bdd_mul
      (tests q es g).aestronglyMeasurable (c := b)
      (Filter.Eventually.of_forall fun z => hb ⟨state q es z,rfl⟩)
  rw [fresh (D F) e _ (piece q es e k) (tests q es g)
    ((hk.comp measurable_fst).indicator (mh q es e)) ?_, piece_val q es hn e he hi]
  intro z w h
  rw [agree q es z w (fun i hi => h i (by rintro rfl; contradiction))]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma bern_step (ps : List (Edge G × ℝ)) (e : Edge G) (a : ℝ)
    (f : List (Edge G × Bool) → ℝ) :
    bern (ps ++ [(e,a)]) f =
    bern ps (fun l => a * f (l ++ [(e,true)]) + (1-a) * f (l ++ [(e,false)])) := by
  induction ps generalizing f with
  | nil => simp [bern]
  | cons p l ih =>
    rcases p with ⟨i,u⟩
    simp only [List.cons_append, bern, ih]

lemma law (es : List (Edge G)) (hn : es.Nodup) (g : Finset (Edge G) → ℝ) :
    (∫ z, g (state q es z) ∂Measure.pi (D F)) =
      bern (actProbs c q.marginal es) (fun l => g (greedy l)) := by
  induction es using List.reverseRecOn generalizing g with
  | nil => simp [state, OnlinePolicy.runList, actProbs, bern, greedy]
  | append_singleton l e ih =>
    obtain ⟨hl,_,he⟩ := List.nodup_append.mp hn
    have h : e ∉ l := fun hm => he e hm e (by simp) rfl
    let a := rate q l e * q.marginal e
    let δ := fun M => g (step e M) - g M
    let g' := fun M => g M + δ M * a
    have ha : actProbs c q.marginal (l ++ [e]) = actProbs c q.marginal l ++ [(e,a)] := by
      unfold actProbs
      rw [List.foldl_append]
      rfl
    have hb (t : List (Edge G × Bool)) :
        a * g (greedy (t ++ [(e,true)])) + (1-a) * g (greedy (t ++ [(e,false)])) =
          g' (greedy t) := by
      have ht : greedy (t ++ [(e,true)]) = step e (greedy t) := by
        simp [greedy, List.foldl_append, step]
        split <;> (rename_i hh; simp [hh])
      have hf : greedy (t ++ [(e,false)]) = greedy t := by simp [greedy, List.foldl_append]
      rw [ht,hf]; unfold g' δ; ring
    have hx (z) : g (state q (l ++ [e]) z) =
        g (state q l z) + δ (state q l z) * piece q l e (fun _ => 1) (z e) := by
      rw [snoc]
      by_cases hh : z e ∈ hit q l e <;> simp [piece, hh, δ]
    obtain ⟨hin,hev⟩ := joint q l e h δ (fun _ => 1) measurable_const (integrable_const _) hl
    rw [ha, bern_step]
    simp only [hb, hx]
    rw [← ih hl g', integral_add (tests_int q l g) hin, hev]
    unfold g'
    rw [integral_add (tests_int q l g) ((tests_int q l δ).mul_const _), integral_mul_const]
    simp only [one_mul]
    rfl

def gain (es : List (Edge G)) (z : Edge G → ℝ × ℝ) :=
  weightOf (fun i => (z i).1) (state q es z)

lemma gain_val (hF : ∀ i, Integrable (fun t : ℝ => t) (F i))
    (es : List (Edge G)) (hn : es.Nodup) :
    Integrable (gain q es) (Measure.pi (D F)) ∧
    (∫ z, gain q es z ∂Measure.pi (D F)) =
      c * ∑ i ∈ es.toFinset, ∫ t, t * q.q i t ∂F i := by
  induction es using List.reverseRecOn with
  | nil => unfold gain; simp [state, OnlinePolicy.runList, weightOf]
  | append_singleton l e ih =>
    obtain ⟨hl,_,he⟩ := List.nodup_append.mp hn
    have h : e ∉ l := fun hm => he e hm e (by simp) rfl
    let f := fun M : Finset (Edge G) => if endsFree M e then (1 : ℝ) else 0
    let term := fun z => f (state q l z) * piece q l e (fun t => t) (z e)
    have step_eq : gain q (l ++ [e]) = (fun z => gain q l z + term z) := by
      funext z
      have he' : e ∉ state q l z := fun hm => h (support q l z e hm)
      unfold gain term
      rw [snoc]
      by_cases hh : z e ∈ hit q l e <;> by_cases hf : endsFree (state q l z) e <;>
        simp [piece, hh, f, hf, step, weightOf, he', add_comm]
    obtain ⟨ht,hv⟩ := joint q l e h f (fun t => t) measurable_id (hF e) hl
    have hm : (∫ z, f (state q l z) ∂Measure.pi (D F)) =
        unmatchedAt c q.marginal l e := law q l hl f
    have hp := lt_of_lt_of_le (show 0 < c by norm_num [c]) (lb q l hl e h)
    rw [hm, ← mul_assoc, rate, mul_div_cancel₀ _ hp.ne'] at hv
    rw [step_eq]
    refine ⟨(ih hl).1.add ht, ?_⟩
    rw [integral_add (ih hl).1 ht, (ih hl).2, hv]
    simp [Finset.sum_insert, h, mul_add, add_comm]

lemma value (hF : ∀ i, Integrable (fun t : ℝ => t) (F i)) (σ : EdgeOrder G) :
    algValue F (policy q) σ = c * q.value := by
  have hu : σ.toList.toFinset = Finset.univ := by
    ext e
    simp only [Finset.mem_univ, iff_true, List.mem_toFinset, EdgeOrder.toList, List.mem_ofFn]
    exact σ.surjective e
  have h := (gain_val q hF σ.toList (List.nodup_ofFn.mpr σ.injective)).2
  rw [hu] at h
  let φ := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Edge G)
  let ψ := MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Edge G → ℝ))
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (Fintype.equivFin (Edge G)))
  have hp : MeasurePreserving (φ.trans ψ) (Measure.pi (D F))
      ((Measure.pi F).prod (Measure.pi (fun _ => U))) :=
    ((MeasurePreserving.id (Measure.pi F)).prod
      (measurePreserving_piCongrLeft (fun _ => U) (Fintype.equivFin (Edge G)))).comp
        (measurePreserving_arrowProdEquivProdArrow ℝ ℝ _ F (fun _ => U))
  exact (hp.integral_comp' (fun p => weightOf p.1 ((policy q).run σ p.1 p.2))).symm.trans h
end
end ProphetRun

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Edge G → Measure ℝ)
    [∀ e, IsProbabilityMeasure (F e)] (hF : ∀ e, Integrable (fun t : ℝ => t) (F e)) :
    (∃ P : OnlinePolicy G, ∀ σ : EdgeOrder G, (337 / 1000 : ℝ) * optValue G F ≤ algValue F P σ) ∧
    ∀ q : ExAnteRule G F, ∃ P : OnlinePolicy G, ∀ σ : EdgeOrder G,
      (337 / 1000 : ℝ) * q.value ≤ algValue F P σ := by
  have ex (q : ExAnteRule G F) : ∃ P : OnlinePolicy G, ∀ σ : EdgeOrder G,
      (337 / 1000 : ℝ) * q.value ≤ algValue F P σ :=
    ⟨ProphetRun.policy q, fun σ => (ProphetRun.value q hF σ).symm.le⟩
  refine ⟨?_, ex⟩
  obtain ⟨q,hq⟩ := prophetOpt G F hF
  rw [← hq]
  exact ex q
