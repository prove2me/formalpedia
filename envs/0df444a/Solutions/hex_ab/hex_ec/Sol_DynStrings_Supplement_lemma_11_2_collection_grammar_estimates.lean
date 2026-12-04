-- Prove2me | solution 1 for DynStrings.Supplement.lemma_11_2_collection_grammar_estimates
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T20:20:49.307208+00:00
-- url     : https://prove2.me/submissions/77d919ba-e912-46c2-bd54-c77dd366b943

import Definitions.hex_ac.hex_40.Def_DynStrings_Supplement_CollParams
import Theorems.hex_fa.hex_da.Thm_DynStrings_theorem_1_3_size_tail_bound
import Theorems.hex_a9.hex_63.Thm_DynStrings_theorem_5_1_relative_grammar_size

open DynStrings DynStrings.Supplement MeasureTheory ProbabilityTheory
open scoped ENNReal

private theorem lg_lower (x : ℝ) : 1 ≤ lg x := by
  rw [lg, ← Real.logb_self_eq_one (b := 2) (by norm_num)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (le_max_left _ _)

private theorem lg_mono : Monotone lg := by
  intro x y h
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity : 0 < max 2 x)
    (max_le_max_left 2 h)

private theorem maxRatio_nonneg (f : ℕ → ℕ) (N : ℕ) : 0 ≤ maxRatio f N := by
  exact (by positivity : 0 ≤ (f 1 : ℝ) / (1 : ℕ)).trans
    (Finset.le_sup' (s := Finset.Icc 1 (max 1 N)) (fun i => (f i : ℝ) / i)
      (b := 1) (Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩))

private theorem enov_beyond (X : List ℕ) (W : Multiset (List ℕ)) {r : ℕ}
    (hr : X.length < r) : enov r X W = 0 := by
  have hz : X.length + 1 - r = 0 := by omega
  simp [enov, subs, hz]

private theorem novelty_ratio_le (X : List ℕ) (W : Multiset (List ℕ)) {r : ℕ}
    (hr : 1 ≤ r) : (enov r X W : ℝ) / r ≤ deltaRel X W := by
  by_cases h : r ≤ X.length
  · exact Finset.le_sup' (s := Finset.Icc 1 (max 1 X.length)) (fun j => (enov j X W : ℝ) / j)
      (b := r) (Finset.mem_Icc.mpr ⟨hr, h.trans (le_max_right _ _)⟩)
  · rw [enov_beyond X W (lt_of_not_ge h), Nat.cast_zero, zero_div]
    exact maxRatio_nonneg (fun r => enov r X W) X.length

private theorem lam_pos (X : List ℕ) (W : Multiset (List ℕ)) : 0 < Lam X W := by
  unfold Lam
  apply Finset.sum_pos'
  · intro j _
    positivity
  · exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), by positivity⟩

private theorem lam_le (X : List ℕ) (W : Multiset (List ℕ)) :
    Lam X W ≤ 3 * (1 + deltaRel X W) * lg X.length := by
  let b := lg (X.length : ℝ)
  let L := ⌈b⌉₊ + 1
  let γ := 1 + deltaRel X W
  have hb := lg_lower (X.length : ℝ)
  have hL : (L : ℝ) ≤ 3 * b := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ b by change 1 ≤ b at hb; linarith)
    dsimp [L]
    push_cast
    linarith only [hc, hb]
  have hγ : 0 ≤ γ := by dsimp [γ]; linarith [show 0 ≤ deltaRel X W from maxRatio_nonneg (fun j => enov j X W) X.length]
  calc
    _ ≤ ∑ _p ∈ Finset.range L, γ := by
      unfold Lam
      apply Finset.sum_le_sum
      intro p _
      refine add_le_add le_rfl ?_
      exact_mod_cast novelty_ratio_le X W (r := 2 ^ p) (Nat.one_le_pow _ _ (by decide))
    _ = (L : ℝ) * γ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
      change (L : ℝ) * γ ≤ 3 * γ * b
      calc
        _ ≤ (3 * b) * γ := mul_le_mul_of_nonneg_right hL hγ
        _ = _ := by ring

private theorem lg_factor_three (z : ℝ) : lg z ≤ 3 * lg (z / 3) := by
  let m := max 2 (z / 3)
  have hm : (2 : ℝ) ≤ m := le_max_left _ _
  have hz : z / 3 ≤ m := le_max_right _ _
  have hm' : 0 < m := by linarith
  have ha : max 2 z ≤ 3 * m := max_le (by linarith) (by linarith)
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (x := max 2 z)
    (by positivity) ha
  have hlog3 : Real.logb 2 (3 : ℝ) ≤ 2 := by
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (by norm_num : 0 < (3 : ℝ)) (show (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ) by norm_num)
    simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hle
  rw [Real.logb_mul (by norm_num) hm'.ne'] at h
  have hlg := lg_lower (z / 3)
  change Real.logb 2 (max 2 z) ≤ 3 * Real.logb 2 m
  change 1 ≤ Real.logb 2 m at hlg
  linarith only [h, hlog3, hlg]

private theorem tau_lower (m : ℝ) {η : ℝ} (hη : 0 < η) (hη₁ : η < 1) :
    lg m ≤ tau m η := by
  have hs : 0 ≤ Real.logb 2 (1 / η) :=
    Real.logb_nonneg (by norm_num) ((le_div_iff₀ hη).2 (by linarith))
  unfold tau
  exact le_add_of_nonneg_right (div_nonneg hs ((by norm_num : (0 : ℝ) ≤ 1).trans (lg_lower _)))

private theorem confidence_threshold_le (X : List ℕ) (W : Multiset (List ℕ))
    {η : ℝ} (hη : 0 < η) (hη₁ : η < 1) :
    Lam X W + (1 + deltaRel X W) * Real.logb 2 (1 / η) /
        lg ((1 + deltaRel X W) * Real.logb 2 (1 / η) / Lam X W) ≤
      3 * ((1 + deltaRel X W) * tau X.length η) := by
  let Λ := Lam X W
  let γ := 1 + deltaRel X W
  let b := lg (X.length : ℝ)
  let s := Real.logb 2 (1 / η)
  have hΛ : 0 < Λ := lam_pos X W
  have hγ : 0 < γ := by dsimp [γ]; linarith [show 0 ≤ deltaRel X W from maxRatio_nonneg (fun i => enov i X W) X.length]
  have hb : 0 < b := (by norm_num : (0 : ℝ) < 1).trans_le (lg_lower _)
  have hs : 0 ≤ s := Real.logb_nonneg (by norm_num) ((le_div_iff₀ hη).2 (by linarith))
  have hL : Λ ≤ 3 * γ * b := lam_le X W
  have hx : (s / b) / 3 ≤ γ * s / Λ := calc
    _ = γ * s / (3 * γ * b) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hγ.le hs) hΛ hL
  have hden : lg (s / b) ≤ 3 * lg (γ * s / Λ) := (lg_factor_three _).trans
    (mul_le_mul_of_nonneg_left (lg_mono hx) (by norm_num))
  have hp (x : ℝ) : 0 < lg x := (by norm_num : (0 : ℝ) < 1).trans_le (lg_lower x)
  have hf : γ * s / lg (γ * s / Λ) ≤ 3 * γ * (s / lg (s / b)) := calc
    _ = (3 * γ * s) / (3 * lg (γ * s / Λ)) := by ring
    _ ≤ (3 * γ * s) / lg (s / b) := div_le_div_of_nonneg_left (by positivity) (hp _) hden
    _ = _ := by ring
  change Λ + γ * s / lg (γ * s / Λ) ≤ 3 * (γ * (b + s / lg (s / b)))
  exact (add_le_add hL hf).trans (by ring_nf; rfl)

private theorem coarse_relative_bound :
    ∃ B : ℝ, 0 < B ∧
      ∀ (X : List ℕ) (W : Multiset (List ℕ)) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (ord : ℕ → Ω → StrSym ℕ → StrSym ℕ → Prop),
        X ≠ [] → IsRandomOrders μ ord → ∀ η : ℝ, 0 < η → η < 1 →
          μ {ω | ENNReal.ofReal (B * ((1 + deltaRel X W) * tau X.length η)) <
            (Grel (fun k => ord k ω) X W : ENNReal)} ≤ ENNReal.ofReal η := by
  obtain ⟨_, _, C, _, _, hC, h⟩ := theorem_5_1_relative_grammar_size
  refine ⟨3 * C, by positivity, ?_⟩
  intro X W Ω _ μ _ ord hX ho η hη hη₁
  have hth := mul_le_mul_of_nonneg_left (confidence_threshold_le X W hη hη₁) hC.le
  rw [← mul_assoc, show C * 3 = 3 * C by ring] at hth
  refine (measure_mono ?_).trans ((h ℕ X W Ω μ ord hX ho).2 η hη hη₁)
  intro ω hw
  change ENNReal.ofReal _ < (Grel (fun k => ord k ω) X W : ENNReal) at hw
  have hbad := (ENNReal.ofReal_le_ofReal hth).trans_lt hw
  change _ < ((Grel (fun k => ord k ω) X W : ℕ) : ℝ)
  rw [← ENNReal.ofReal_natCast] at hbad
  exact (ENNReal.ofReal_lt_ofReal_iff'.mp hbad).1

private theorem sigma_le_delta {α : Type} [DecidableEq α] (S : List α) :
    (sigma S : ℝ) ≤ delta S := by
  have h := Finset.le_sup' (s := Finset.Icc 1 (max 1 S.length))
    (fun m => (dsub m S : ℝ) / m)
    (b := 1) (Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩)
  simpa [sigma, delta, maxRatio] using h

private theorem deltaRel_zero {α : Type} [DecidableEq α] (S : List α) :
    deltaRel S 0 = delta S := by
  simp [deltaRel, delta, enov, subsColl, dsub]

section Exposure

variable {α Ω : Type} [DecidableEq α]

private abbrev Order (α : Type) := StrSym α → StrSym α → Prop
private abbrev EvenRound := {j : ℕ // Even j ∧ 2 ≤ j}

private abbrev history (ord : ℕ → Ω → Order α) (k : ℕ) : MeasurableSpace Ω :=
  ⨆ (j : EvenRound) (_ : j.1 ≤ k), MeasurableSpace.comap (ord j.1) inferInstance

private theorem history_mono (ord : ℕ → Ω → Order α) : Monotone (history ord) :=
  fun _ _ h => iSup_le fun j => iSup_le fun hj => le_iSup_of_le j (le_iSup_of_le (hj.trans h) le_rfl)

private theorem history_le {m : MeasurableSpace Ω} {μ : @Measure Ω m}
    {ord : ℕ → Ω → Order α} (ho : IsRandomOrders (Ω := Ω) μ ord) (k : ℕ) :
    history ord k ≤ m := by
  apply iSup_le
  intro j
  exact iSup_le fun _ => (ho.measurable j.1 j.2.1 j.2.2).comap_le

private theorem measurable_order_history (ord : ℕ → Ω → Order α) (j : EvenRound) {k : ℕ}
    (hj : j.1 ≤ k) : @Measurable Ω (Order α) (history ord k) _ (ord j.1) :=
  measurable_iff_comap_le.mpr (le_iSup_of_le j (le_iSup_of_le hj le_rfl))

private def weakenSimple {β : Type} {m m' : MeasurableSpace Ω}
    (f : @SimpleFunc Ω m β) (h : m ≤ m') : @SimpleFunc Ω m' β :=
  ⟨@SimpleFunc.toFun Ω m β f, fun v => h _ (@SimpleFunc.measurableSet_fiber' Ω m β f v),
    @SimpleFunc.finite_range' Ω m β f⟩

@[simp] private theorem weakenSimple_apply {β : Type} {m m' : MeasurableSpace Ω}
    (f : @SimpleFunc Ω m β) (h : m ≤ m') (ω : Ω) : weakenSimple f h ω = f ω := rfl

private noncomputable def filterSimple {β : Type} [MeasurableSpace Ω] (P : β → Ω → Prop)
    (hP : ∀ b, MeasurableSet {ω | P b ω}) : List β → SimpleFunc Ω (List β)
  | [] => SimpleFunc.const Ω []
  | b :: l =>
    let tail := filterSimple P hP l
    SimpleFunc.piecewise {ω | P b ω} (hP b) (tail.map (List.cons b)) tail

private abbrev simpleValue {β : Type} {m : MeasurableSpace Ω} (f : @SimpleFunc Ω m β) :
    Ω → β := @SimpleFunc.toFun Ω m β f

private noncomputable abbrev simpleRange {β : Type} {m : MeasurableSpace Ω} (f : @SimpleFunc Ω m β) :
    Finset β := @SimpleFunc.range Ω β m f

private theorem mem_simpleRange {β : Type} {m : MeasurableSpace Ω}
    (f : @SimpleFunc Ω m β) (ω : Ω) :
    simpleValue f ω ∈ simpleRange f := @SimpleFunc.mem_range_self Ω β m f ω

open Classical in
private theorem filterSimple_apply {β : Type} [MeasurableSpace Ω] (P : β → Ω → Prop)
    (hP : ∀ b, MeasurableSet {ω | P b ω}) (l : List β) (ω : Ω) :
    filterSimple P hP l ω = l.filter (fun b => decide (P b ω)) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [filterSimple, SimpleFunc.piecewise_apply, Set.mem_ofPred_eq, SimpleFunc.map_apply,
      List.filter_cons, ih, decide_eq_true_eq]

private theorem measurable_comparison [MeasurableSpace Ω] {r : Ω → Order α}
    (hr : Measurable r) (A B : StrSym α) : MeasurableSet {ω | r ω A B} := by
  have h : Measurable (fun ω => r ω A B) :=
    (measurable_pi_apply B).comp ((measurable_pi_apply A).comp hr)
  exact (h (MeasurableSet.singleton True)).congr (by ext ω; simp)

private theorem measurable_cut [MeasurableSpace Ω] {ord : ℕ → Ω → Order α} {j : ℕ}
    (hr : Measurable (ord j)) (w : List (StrSym α)) (c : ℕ) :
    MeasurableSet {ω | IsCut (fun j => ord j ω) j w c} := by
  simp only [IsCut]
  apply (MeasurableSet.const _).union
  apply (MeasurableSet.const _).union
  refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_)
  apply (MeasurableSet.const _).union
  apply (MeasurableSet.const _).union
  refine (MeasurableSet.const _).inter ?_
  cases ha : w[c - 2]? <;> cases hb : w[c - 1]? <;> cases hc : w[c]? <;>
    simp [ha, hb, hc, and_assoc]
  all_goals first | exact MeasurableSet.const _ |
    exact (measurable_comparison hr _ _).inter (measurable_comparison hr _ _)

private noncomputable def blockSimple [MeasurableSpace Ω] (ord : ℕ → Ω → Order α)
    (j : ℕ) (hr : Measurable (ord j)) (w : List (StrSym α)) :
    SimpleFunc Ω (List (StrSym α)) :=
  (filterSimple (fun c ω => IsCut (fun j => ord j ω) j w c)
    (measurable_cut hr w) (List.range (w.length + 1))).map fun L =>
      (L.zip L.tail).flatMap fun p =>
        if 2 ≤ p.2 - p.1 then [.tuple (frag w p.1 p.2)] else frag w p.1 p.2

private theorem blockSimple_apply [MeasurableSpace Ω] (ord : ℕ → Ω → Order α)
    (j : ℕ) (hr : Measurable (ord j)) (w : List (StrSym α)) (ω : Ω) :
    blockSimple ord j hr w ω = blockRound (fun j => ord j ω) j w := by
  simp [blockSimple, filterSimple_apply, blockRound, blockIntervals, cuts]

private noncomputable def levelsSimple (ord : ℕ → Ω → Order α) (X : List α) :
    (k : ℕ) → @SimpleFunc Ω (history ord k) (List (StrSym α))
  | 0 => @SimpleFunc.const Ω _ (history ord 0) (X.map StrSym.term)
  | k + 1 =>
    letI := history ord (k + 1)
    let prev : SimpleFunc Ω (List (StrSym α)) :=
      weakenSimple (levelsSimple ord X k) (history_mono ord (Nat.le_succ k))
    if h : (k + 1) % 2 = 1 then prev.map (runRound (k + 1))
    else
      let j : EvenRound := ⟨k + 1, Nat.even_iff.mpr (by omega), by omega⟩
      prev.bind (blockSimple ord (k + 1) (measurable_order_history ord j le_rfl))

private theorem levelsSimple_apply (ord : ℕ → Ω → Order α) (X : List α) (k : ℕ) (ω : Ω) :
    levelsSimple ord X k ω = level (fun j => ord j ω) X k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [levelsSimple, level, DynStrings.round]
    split
    · simp [ih]
    · simp [blockSimple_apply, ih]

end Exposure

section Measurability
variable {Ω : Type} [MeasurableSpace Ω]
private noncomputable def simpleUnion {β : Type} [DecidableEq β] [MeasurableSpace Ω]
    {ι : Type} (f : ι → SimpleFunc Ω (Finset β)) (s : Finset ι) :
    SimpleFunc Ω (Finset β) :=
  s.toList.foldr (fun i z => ((f i).pair z).map (fun p => p.1 ∪ p.2))
    (SimpleFunc.const Ω ∅)

private theorem simpleUnion_apply {β : Type} [DecidableEq β] [MeasurableSpace Ω]
    {ι : Type} (f : ι → SimpleFunc Ω (Finset β)) (s : Finset ι) (ω : Ω) :
    simpleUnion f s ω = s.biUnion (fun i => f i ω) := by
  classical
  ext B
  have h (L : List ι) : B ∈
      (L.foldr (fun i z => ((f i).pair z).map (fun p => p.1 ∪ p.2)) (SimpleFunc.const Ω ∅)) ω ↔
      ∃ i ∈ L, B ∈ f i ω := by
    induction L with
    | nil => simp
    | cons i L ih => simp only [List.foldr_cons, SimpleFunc.map_apply, SimpleFunc.pair_apply,
        Finset.mem_union, ih, List.mem_cons]; aesop
  simp [simpleUnion, h]

private noncomputable def grammarSimple {μ : Measure Ω} {ord : ℕ → Ω → Order ℕ}
    (ho : IsRandomOrders μ ord) (X : List ℕ) : SimpleFunc Ω (Finset (StrSym ℕ)) :=
  (weakenSimple (levelsSimple ord X (kappa X.length)) (history_le ho _)).map StrSym.symsL

private theorem grammarSimple_apply {μ : Measure Ω} {ord : ℕ → Ω → Order ℕ}
    (ho : IsRandomOrders μ ord) (X : List ℕ) (ω : Ω) :
    grammarSimple ho X ω = grammar (fun k => ord k ω) X := by
  simp [grammarSimple, levelsSimple_apply, grammar]

private theorem union_weight_measurable {μ : Measure Ω} {ord : ℕ → Ω → Order ℕ}
    (ho : IsRandomOrders μ ord) (W : Multiset (List ℕ)) :
    Measurable (fun ω => ((∑ A ∈ W.toFinset.biUnion
      (fun Z => grammar (fun k => ord k ω) Z), StrSym.weight A : ℕ) : ENNReal)) := by
  let f := (simpleUnion (grammarSimple ho) W.toFinset).map
    fun G => ((∑ A ∈ G, StrSym.weight A : ℕ) : ENNReal)
  have hf (ω : Ω) : f ω = ((∑ A ∈ W.toFinset.biUnion
      (fun Z => grammar (fun k => ord k ω) Z), StrSym.weight A : ℕ) : ENNReal) := by
    simp [f, simpleUnion_apply, grammarSimple_apply]
  have he := funext hf
  rw [← he]
  exact f.measurable

private theorem size_measurable {μ : Measure Ω} {ord : ℕ → Ω → Order ℕ}
    (ho : IsRandomOrders μ ord) (X : List ℕ) :
    Measurable (fun ω => (size (fun k => ord k ω) X : ℝ)) := by
  let f := (grammarSimple ho X).map fun G => ((∑ A ∈ G, StrSym.weight A : ℕ) : ℝ)
  have he : (fun ω => (size (fun k => ord k ω) X : ℝ)) = f := by
    funext ω
    simp [f, grammarSimple_apply, size]
  rw [he]
  exact f.measurable

private theorem layer_tail_bound {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : AEMeasurable f μ) (hn : ∀ ω, 0 ≤ f ω) {u a : ℝ} (hu : 0 ≤ u) (ha : 0 < a)
    (ht : ∀ t, u ≤ t → μ {ω | t < f ω} ≤ ENNReal.ofReal (Real.exp (-(a * t)))) :
    (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) ≤ ENNReal.ofReal (u + 1 / a) := by
  rw [lintegral_eq_lintegral_meas_lt μ (Filter.Eventually.of_forall hn) hf]
  let v := volume.restrict (Set.Ioi (0 : ℝ))
  let g (t : ℝ) := (Set.Ioc 0 u).indicator (fun _ => (1 : ENNReal)) t
  let e (t : ℝ) := ENNReal.ofReal (Real.exp (-(a * t)))
  have hb : (∫⁻ t, μ {ω | t < f ω} ∂v) ≤ ∫⁻ t, g t + e t ∂v := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi] with t ht₀
    by_cases htu : t ≤ u
    · have hn : 0 < t := ht₀
      have hmem : t ∈ Set.Ioc 0 u := ⟨hn, htu⟩
      have he : g t = 1 := Set.indicator_of_mem hmem _
      rw [he]
      have h : μ {ω | t < f ω} ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      exact h.trans (le_add_of_nonneg_right bot_le)
    · exact (ht t (le_of_not_ge htu)).trans (le_add_of_nonneg_left bot_le)
  have hg : (∫⁻ t, g t ∂v) = ENNReal.ofReal u := by
    rw [lintegral_indicator_const measurableSet_Ioc, one_mul]
    change volume.restrict (Set.Ioi (0 : ℝ)) (Set.Ioc 0 u) = _
    rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self, Real.volume_Ioc, sub_zero]
  have he : (∫⁻ t, e t ∂v) = ENNReal.ofReal (1 / a) := by
    change (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(a * t)))) = _
    simp_rw [← neg_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_exp_mul_Ioi (show -a < 0 by linarith) 0)
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le),
      integral_exp_mul_Ioi (show -a < 0 by linarith)]
    simp
  calc
    _ ≤ ∫⁻ t, g t + e t ∂v := hb
    _ = ENNReal.ofReal u + ENNReal.ofReal (1 / a) := by
      rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioc), hg, he]
    _ = _ := (ENNReal.ofReal_add hu (by positivity)).symm

private theorem expected_size :
    ∃ B : ℝ, 0 < B ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (ord : ℕ → Ω → Order ℕ)
      (ho : IsRandomOrders μ ord) (X : List ℕ), 2 ≤ sigma X →
      (∫⁻ ω, (size (fun k => ord k ω) X : ENNReal) ∂μ) ≤ ENNReal.ofReal (B * Dspace X) := by
  obtain ⟨A, a, _, hA, ha, _, htail⟩ := theorem_1_3_size_tail_bound
  let K := max A 2
  refine ⟨K + 1 / a, by have h : (2 : ℝ) ≤ K := le_max_right _ _; positivity, ?_⟩
  intro Ω _ μ _ ord ho X hσ
  have hδ : 0 < delta X :=
    (by norm_num : (0 : ℝ) < 2).trans_le
      ((by exact_mod_cast hσ : (2 : ℝ) ≤ sigma X).trans (sigma_le_delta X))
  have hD : delta X ≤ Dspace X :=
    le_mul_of_one_le_right hδ.le (lg_lower _)
  have hD₀ : 0 < Dspace X := hδ.trans_le hD
  have hK : A ≤ K := le_max_left _ _
  have hK₂ : 2 ≤ K := le_max_right _ _
  have ht (t : ℝ) (ht : K * Dspace X ≤ t) :
      μ {ω | t < (size (fun k => ord k ω) X : ℝ)} ≤ ENNReal.ofReal (Real.exp (-(a / delta X * t))) := by
    have ht₁ := (mul_le_mul_of_nonneg_right hK hD₀.le).trans ht
    refine ((htail ℕ X Ω μ ord ho hσ).1 t ht₁).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    have hratio : 2 ≤ t / Dspace X :=
      (le_div_iff₀ hD₀).2 ((mul_le_mul_of_nonneg_right hK₂ hD₀.le).trans ht)
    have hlog : 1 ≤ Real.logb 2 (t / Dspace X) := by
      rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hratio
    have ht₀ : 0 ≤ t := (mul_nonneg (by linarith) hD₀.le).trans ht
    have h := mul_le_mul_of_nonneg_left hlog (show 0 ≤ a * (t / delta X) by positivity)
    calc
      _ ≤ -(a * (t / delta X)) := by linarith
      _ = _ := by ring
  have hmeas : AEMeasurable (fun ω => (size (fun k => ord k ω) X : ℝ)) μ :=
    (size_measurable ho X).aemeasurable
  have hi := layer_tail_bound (μ := μ) hmeas (fun _ => Nat.cast_nonneg _)
    (show 0 ≤ K * Dspace X by positivity) (div_pos ha hδ) ht
  have hcoeff : K * Dspace X + 1 / (a / delta X) ≤ (K + 1 / a) * Dspace X := calc
    _ = K * Dspace X + (1 / a) * delta X := by field_simp
    _ ≤ K * Dspace X + (1 / a) * Dspace X := by gcongr
    _ = _ := by ring
  simpa only [ENNReal.ofReal_natCast] using hi.trans (ENNReal.ofReal_le_ofReal hcoeff)

end Measurability

section Padding

variable {α : Type}

private theorem cuts_increasing (lt : ℕ → StrSym α → StrSym α → Prop)
    (k : ℕ) (w : List (StrSym α)) :
    (cuts lt k w).Pairwise (· < ·) := by
  unfold cuts
  exact List.Pairwise.filter _ List.pairwise_lt_range

private theorem mem_cuts {lt : ℕ → StrSym α → StrSym α → Prop}
    {k : ℕ} {w : List (StrSym α)} {a : ℕ} :
    a ∈ cuts lt k w ↔ a ≤ w.length ∧ IsCut lt k w a := by
  classical
  simp [cuts]

private theorem mem_of_mem_frag {w : List (StrSym α)} {a b : ℕ} {A : StrSym α}
    (h : A ∈ frag w a b) : A ∈ w :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

variable [DecidableEq α]

private theorem group_sublist {w g : List (StrSym α)}
    (hg : g ∈ w.splitBy (fun a b => decide (a = b))) : g.Sublist w := by
  have h := List.sublist_flatten_of_mem hg
  rwa [List.flatten_splitBy] at h

private theorem group_eq_head {w g : List (StrSym α)} {B A : StrSym α}
    (hg : B :: g ∈ w.splitBy (fun a b => decide (a = b))) (hA : A ∈ B :: g) : A = B := by
  have hc : (B :: g).IsChain Eq := (List.isChain_of_mem_splitBy hg).imp (by simp)
  rcases List.mem_cons.mp hA with h | h
  · exact h
  · exact ((List.pairwise_cons.mp hc.pairwise).1 A h).symm

private theorem frag_length {β : Type} (w : List β) {a b : ℕ} (hb : b ≤ w.length) :
    (frag w a b).length = b - a := by
  simp only [frag, List.length_take, List.length_drop]
  exact min_eq_left (Nat.sub_le_sub_right hb _)

private theorem frag_join {β : Type} (w : List β) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    frag w a b ++ frag w b c = frag w a c := by
  dsimp [frag]
  rw [show c - a = b - a + (c - b) by omega, List.take_add, List.drop_drop]
  rw [show a + (b - a) = b by omega]

omit [DecidableEq α] in
omit [DecidableEq α] in
private theorem cuts_endpoints (lt : ℕ → StrSym α → StrSym α → Prop)
    (k : ℕ) (w : List (StrSym α)) :
    ∃ L : List ℕ, cuts lt k w = 0 :: L ∧ (0 :: L).getLast (by simp) = w.length := by
  have hzero : 0 ∈ cuts lt k w := mem_cuts.mpr ⟨Nat.zero_le _, Or.inl rfl⟩
  have hend : w.length ∈ cuts lt k w := mem_cuts.mpr ⟨le_rfl, Or.inr (Or.inl rfl)⟩
  have hsorted := cuts_increasing lt k w
  cases heq : cuts lt k w with
  | nil => simp [heq] at hzero
  | cons c L =>
    rw [heq] at hzero hsorted hend
    have hc : c = 0 := by
      rcases List.mem_cons.mp hzero with h | h
      · exact h.symm
      · exact (Nat.not_lt_zero _ ((List.pairwise_cons.mp hsorted).1 0 h)).elim
    subst c
    refine ⟨L, rfl, le_antisymm ?_ ?_⟩
    · exact (mem_cuts.mp (by rw [heq]; exact List.getLast_mem _)).1
    · rw [List.getLast_eq_getElem]
      obtain ⟨i, hi, hval⟩ := List.getElem_of_mem hend
      have hj : (0 :: L).length - 1 < (0 :: L).length := by simp
      rcases eq_or_lt_of_le (show i ≤ (0 :: L).length - 1 by omega) with he | hi'
      · subst i
        exact hval.ge
      · exact hval ▸ (List.pairwise_iff_getElem.mp hsorted i ((0 :: L).length - 1) hi hj hi').le

omit [DecidableEq α] in
private theorem block_valid {lt : ℕ → StrSym α → StrSym α → Prop}
    {k : ℕ} {w : List (StrSym α)} {a b : ℕ} (h : (a, b) ∈ blockIntervals lt k w) :
    a < b ∧ b ≤ w.length := by
  let L := cuts lt k w
  change (a, b) ∈ L.zip L.tail at h
  obtain ⟨j, hj, heq⟩ := List.getElem_of_mem h
  rw [List.getElem_zip, List.getElem_tail] at heq
  have hlen : j + 1 < L.length := by
    simp only [List.length_zip, List.length_tail] at hj
    omega
  have hj' : j < L.length := Nat.lt_of_succ_lt hlen
  have ha : L[j] = a := congrArg Prod.fst heq
  have hb : L[j + 1] = b := congrArg Prod.snd heq
  have hp : L.Pairwise (· < ·) := cuts_increasing lt k w
  exact ⟨(congrArg₂ (· < ·) ha hb).mp
    (List.pairwise_iff_getElem.mp hp j (j + 1) hj' hlen (Nat.lt_succ_self _)),
    (mem_cuts.mp (hb ▸ List.getElem_mem hlen)).1⟩

private def blockRoot (w : List (StrSym α)) (p : ℕ × ℕ) : StrSym α :=
  if 2 ≤ p.2 - p.1 then .tuple (frag w p.1 p.2)
  else (frag w p.1 p.2).headD (.tuple [])

omit [DecidableEq α] in
private theorem block_as_map (lt : ℕ → StrSym α → StrSym α → Prop) (k : ℕ)
    (w : List (StrSym α)) :
    blockRound lt k w = (blockIntervals lt k w).map (blockRoot w) := by
  calc
    _ = (blockIntervals lt k w).flatMap (fun p => [blockRoot w p]) := by
      unfold blockRound
      apply List.flatMap_congr
      rintro ⟨a, b⟩ hp
      have ⟨hab, hb⟩ := block_valid hp
      dsimp [blockRoot]
      split
      next _ => rfl
      next h =>
        have hlen : (frag w a b).length = 1 := by rw [frag_length w hb]; omega
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
        simp [hx]
    _ = _ := by
      rw [List.flatMap_def]
      change ((blockIntervals lt k w).map ((fun c => [c]) ∘ blockRoot w)).flatten = _
      rw [← List.map_map, ← List.flatMap_def, List.flatMap_singleton']

private def HeadPaused (k : ℕ) (v : List (StrSym α)) : Prop :=
  ∃ A, v.head? = some A ∧ ¬ Active k A

private def LastPaused (k : ℕ) (u : List (StrSym α)) : Prop :=
  ∃ A, u.getLast? = some A ∧ ¬ Active k A

omit [DecidableEq α] in
private theorem cut_append_left_iff (lt : ℕ → StrSym α → StrSym α → Prop) (k : ℕ)
    (u v : List (StrSym α)) {i : ℕ} (hi : 0 < i) (hiu : i < u.length) :
    IsCut lt k (u ++ v) i ↔ IsCut lt k u i := by
  have hL : i < (u ++ v).length := by simp only [List.length_append]; omega
  have hi1 : i - 1 < u.length := by omega
  have hi2 : i - 2 < u.length := by omega
  simp only [IsCut, Nat.ne_of_gt hi, Nat.ne_of_lt hiu, Nat.ne_of_lt hL, false_or,
    hi, hiu, hL, true_and, List.getElem?_append_left hiu, List.getElem?_append_left hi1,
    List.getElem?_append_left hi2]

omit [DecidableEq α] in
private theorem join_is_cut (lt : ℕ → StrSym α → StrSym α → Prop) (k : ℕ)
    (u v : List (StrSym α)) (hu : 0 < u.length) (hv : 0 < v.length)
    (hp : LastPaused k u ∨ HeadPaused k v) : IsCut lt k (u ++ v) u.length := by
  have hlt : u.length < (u ++ v).length := by simpa
  refine Or.inr (Or.inr ⟨hu, hlt, ?_⟩)
  rcases hp with ⟨A, hA, hp⟩ | ⟨A, hA, hp⟩
  · exact Or.inl ⟨A, by
      rw [List.getElem?_append_left (by omega), ← List.getLast?_eq_getElem?]
      exact hA, hp⟩
  · exact Or.inr (Or.inl ⟨A, by
      rw [List.getElem?_append_right le_rfl, Nat.sub_self, ← List.head?_eq_getElem?]
      exact hA, hp⟩)

omit [DecidableEq α] in
private theorem cut_append_right_iff (lt : ℕ → StrSym α → StrSym α → Prop)
    (hlt : IsOrderFamily lt) {k : ℕ} (hk : Even k) (hk₂ : 2 ≤ k)
    (u v : List (StrSym α)) (hu : 0 < u.length)
    (hp : LastPaused k u ∨ HeadPaused k v) {i : ℕ} (hi : 0 < i) (hiv : i < v.length) :
    IsCut lt k (u ++ v) (u.length + i) ↔ IsCut lt k v i := by
  have hl : u.length + i < (u ++ v).length := by simp [hiv]
  have h₀ : (u ++ v)[u.length + i]? = v[i]? := by
    rw [List.getElem?_append_right (by omega)]
    simp
  have h₁ : (u ++ v)[u.length + i - 1]? = v[i - 1]? := by
    rw [List.getElem?_append_right (by omega)]
    congr 1
    omega
  have hni : 0 < u.length + i := by omega
  simp only [IsCut, Nat.ne_of_gt hi, Nat.ne_of_lt hiv, Nat.ne_of_gt hni,
    Nat.ne_of_lt hl, false_or, hi, hiv, hl, hni, true_and, h₀, h₁]
  by_cases hi₂ : 1 < i
  · have h₂ : (u ++ v)[u.length + i - 2]? = v[i - 2]? := by
      rw [List.getElem?_append_right (by omega)]
      congr 1
      omega
    simp only [hi₂, show 1 < u.length + i by omega, h₂, true_and]
  · have he : i = 1 := by omega
    subst i
    simp only [Nat.sub_self, lt_self_iff_false, false_and, or_false]
    rcases hp with ⟨A, hA, hpa⟩ | ⟨B, hB, hpb⟩
    · constructor
      · intro h
        rcases h with hz | hz | ⟨_, D, B, C, hD, hB, _, hBD, _⟩
        · exact Or.inl hz
        · exact Or.inr hz
        · by_cases hact : Active k B
          · have hlast : (u ++ v)[u.length + 1 - 2]? = some A := by
              rw [List.getElem?_append_left (by omega)]
              rw [show u.length + 1 - 2 = u.length - 1 by omega, ← List.getLast?_eq_getElem?]
              exact hA
            have heq : D = A := Option.some.inj (hD.symm.trans hlast)
            subst D
            let inst : IsStrictTotalOrder (StrSym α) (lt k) := hlt.strictTotal _ hk hk₂
            exact (asymm hBD (hlt.pausedFirst k hk hk₂ A B hpa hact)).elim
          · exact Or.inl ⟨B, hB, hact⟩
      · intro h
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    · rw [List.head?_eq_getElem?] at hB
      have hex : ∃ B, v[0]? = some B ∧ ¬ Active k B := ⟨B, hB, hpb⟩
      exact ⟨fun _ => Or.inl hex, fun _ => Or.inl hex⟩

omit [DecidableEq α] in
private theorem cuts_append (lt : ℕ → StrSym α → StrSym α → Prop)
    (hlt : IsOrderFamily lt) {k : ℕ} (hk : Even k) (hk₂ : 2 ≤ k)
    (u v : List (StrSym α)) (hu : 0 < u.length) (hv : 0 < v.length)
    (hp : LastPaused k u ∨ HeadPaused k v) :
    cuts lt k (u ++ v) = cuts lt k u ++ ((cuts lt k v).tail.map (u.length + ·)) := by
  obtain ⟨R, hR, _⟩ := cuts_endpoints lt k v
  have hs : (0 :: R).Pairwise (· < ·) := hR ▸ cuts_increasing lt k v
  have hpos (i : ℕ) (hi : i ∈ R) : 0 < i := (List.pairwise_cons.mp hs).1 i hi
  have hLeft (i : ℕ) (hi : i ≤ u.length) : IsCut lt k (u ++ v) i ↔ IsCut lt k u i := by
    by_cases h₀ : i = 0
    · subst i
      exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
    by_cases he : i = u.length
    · subst i
      exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => join_is_cut lt k u v hu hv hp⟩
    · exact cut_append_left_iff lt k u v (by omega) (by omega)
  have hRight (i : ℕ) (h₀ : 0 < i) (hi : i ≤ v.length) :
      IsCut lt k (u ++ v) (u.length + i) ↔ IsCut lt k v i := by
    by_cases he : i = v.length
    · subst i
      exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => Or.inr (Or.inl List.length_append.symm)⟩
    · exact cut_append_right_iff lt hlt hk hk₂ u v hu hp h₀ (by omega)
  rw [hR, List.tail_cons]
  apply (cuts_increasing lt k (u ++ v)).eq_of_mem_iff
  · apply List.pairwise_append.mpr
    refine ⟨cuts_increasing lt k u, ?_, ?_⟩
    · exact List.pairwise_map.mpr ((List.pairwise_cons.mp hs).2.imp (by omega))
    · intro a ha b hb
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
      have := (mem_cuts.mp ha).1
      have := hpos i hi
      omega
  · intro z
    simp only [mem_cuts, List.mem_append, List.mem_map]
    constructor
    · intro ⟨hz, hzc⟩
      by_cases h : z ≤ u.length
      · exact Or.inl ⟨h, (hLeft _ h).1 hzc⟩
      · let i := z - u.length
        have hz' : u.length + i = z := by dsimp [i]; omega
        have hi : i ≤ v.length := by dsimp [i]; simp only [List.length_append] at hz; omega
        have hi₀ : 0 < i := by dsimp [i]; omega
        have hmem : i ∈ cuts lt k v := mem_cuts.mpr ⟨hi, (hRight i hi₀ hi).1 (hz'.symm ▸ hzc)⟩
        rw [hR] at hmem
        exact Or.inr ⟨i, (List.mem_cons.mp hmem).resolve_left hi₀.ne', hz'⟩
    · rintro (⟨hz, hc⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨by simp only [List.length_append]; omega, (hLeft _ hz).2 hc⟩
      · have hmem : i ∈ cuts lt k v := by rw [hR]; exact List.mem_cons_of_mem _ hi
        obtain ⟨hi₁, hi₂⟩ := mem_cuts.mp hmem
        exact ⟨by simp [hi₁], (hRight i (hpos i hi) hi₁).2 hi₂⟩

private theorem zip_tail_append {L R : List ℕ} {x : ℕ} (hx : L.getLast? = some x) :
    (L ++ R).zip (L ++ R).tail = L.zip L.tail ++ (x :: R).zip R := by
  induction L with
  | nil => simp at hx
  | cons a L ih =>
    cases L with
    | nil =>
      have hx' : a = x := by simpa using hx
      subst x
      simp
    | cons b L =>
      simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.cons_append]
      have hh := ih (by simpa using hx)
      exact congrArg ((a, b) :: ·) hh

omit [DecidableEq α] in
private theorem blocks_append (lt : ℕ → StrSym α → StrSym α → Prop)
    (hlt : IsOrderFamily lt) {k : ℕ} (hk : Even k) (hk₂ : 2 ≤ k)
    (u v : List (StrSym α)) (hu : 0 < u.length) (hv : 0 < v.length)
    (hp : LastPaused k u ∨ HeadPaused k v) :
    blockIntervals lt k (u ++ v) =
      blockIntervals lt k u ++ (blockIntervals lt k v).map
        (fun p => (u.length + p.1, u.length + p.2)) := by
  obtain ⟨R, hR, _⟩ := cuts_endpoints lt k v
  obtain ⟨L, hL, hlast⟩ := cuts_endpoints lt k u
  have huLast : (cuts lt k u).getLast? = some u.length := by
    rw [hL, List.getLast?_eq_some_getLast (by simp), hlast]
  unfold blockIntervals
  rw [cuts_append lt hlt hk hk₂ u v hu hv hp, zip_tail_append huLast, hR, List.tail_cons]
  congr 1
  have hcons : u.length :: R.map (u.length + ·) = (0 :: R).map (u.length + ·) := by simp
  rw [hcons, List.zip_map]
  rfl

omit [DecidableEq α] in
private theorem frag_left_append {β : Type} (u v : List β) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ u.length) : frag (u ++ v) a b = frag u a b := by
  unfold frag
  rw [List.drop_append_of_le_length (hab.trans hb), List.take_append_of_le_length]
  simpa only [List.length_drop] using Nat.sub_le_sub_right hb a

private theorem frag_right_append {β : Type} (u v : List β) (a b : ℕ) :
    frag (u ++ v) (u.length + a) (u.length + b) = frag v a b := by
  unfold frag
  rw [← List.drop_drop, List.drop_left, Nat.add_sub_add_left]

omit [DecidableEq α] in
private theorem blockRound_append (lt : ℕ → StrSym α → StrSym α → Prop)
    (hlt : IsOrderFamily lt) {k : ℕ} (hk : Even k) (hk₂ : 2 ≤ k)
    (u v : List (StrSym α)) (hp : LastPaused k u ∨ HeadPaused k v) :
    blockRound lt k (u ++ v) = blockRound lt k u ++ blockRound lt k v := by
  have hnil : blockRound lt k [] = [] := by
    classical
    simp [blockRound, blockIntervals, cuts, IsCut]
  rcases eq_or_ne u [] with rfl | hu
  · simp [hnil]
  rcases eq_or_ne v [] with rfl | hv
  · simp [hnil]
  simp only [block_as_map]
  rw [blocks_append lt hlt hk hk₂ u v (List.length_pos_iff.mpr hu) (List.length_pos_iff.mpr hv) hp,
    List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    rintro ⟨a, b⟩ h
    obtain ⟨hab, hb⟩ := block_valid h
    simp only [blockRoot, frag_left_append u v hab.le hb]
  · apply List.map_congr_left
    rintro ⟨a, b⟩ _
    simp only [Function.comp_apply, blockRoot, Nat.add_sub_add_left, frag_right_append]

private theorem runRound_append (k : ℕ) (u v : List (StrSym α))
    (h : ∀ A ∈ u.getLast?, ∀ B ∈ v.head?, A ≠ B) :
    runRound k (u ++ v) = runRound k u ++ runRound k v := by
  classical
  unfold runRound
  rw [List.splitBy_append (fun A hA B hB => decide_eq_false (h A hA B hB)),
    List.flatMap_append]

private theorem runRound_single (k : ℕ) (A : StrSym α) :
    runRound k [A] = [A] := by
  simp [runRound, List.splitBy, List.splitBy.loop]

omit [DecidableEq α] in
private theorem blockRound_single (lt : ℕ → StrSym α → StrSym α → Prop) (k : ℕ)
    (A : StrSym α) : blockRound lt k [A] = [A] := by
  classical
  simp [blockRound, blockIntervals, cuts, IsCut, List.range_succ, frag]

private theorem runRound_replicate (k n : ℕ) (A : StrSym α) (hn : 2 ≤ n) (ha : Active k A) :
    runRound k (List.replicate n A) = [.run A n] := by
  classical
  have hp : (List.replicate n A).Pairwise Eq := by simp
  have hc : (List.replicate n A).IsChain (fun a b => decide (a = b) = true) :=
    hp.isChain.imp (by intro A B h; simp [h])
  have hne : List.replicate n A ≠ [] := by simp [show n ≠ 0 by omega]
  unfold runRound
  rw [List.splitBy_of_isChain hne hc, List.flatMap_singleton]
  cases n with
  | zero => omega
  | succ n => simp [List.replicate_succ, hn, ha]

omit [DecidableEq α] in
open Classical in
private noncomputable def runPiece (k : ℕ) : List (StrSym α) → List (StrSym α)
  | [] => []
  | A :: rest => if 2 ≤ (A :: rest).length ∧ Active k A
      then [.run A (A :: rest).length] else A :: rest

private theorem runRound_as_flatMap (k : ℕ) (w : List (StrSym α)) :
    runRound k w = (w.splitBy (fun a b => decide (a = b))).flatMap (runPiece k) := by
  unfold runRound
  apply List.flatMap_congr
  intro g _
  cases g <;> simp only [runPiece]

private def RunLink (k : ℕ) (A B : StrSym α) : Prop := A = B ∧ Active k A

private def ChunksSeparated {β : Type} (R : β → β → Prop) (u v : List β) : Prop :=
  ∀ a ∈ u.getLast?, ∀ b ∈ v.head?, ¬ R a b

open Classical in
private noncomputable def splitInactive (k : ℕ) : List (StrSym α) → List (List (StrSym α))
  | [] => []
  | A :: g => if Active k A then [A :: g] else (A :: g).map (fun B => [B])

private noncomputable def runParts (k : ℕ) (w : List (StrSym α)) : List (List (StrSym α)) :=
  (w.splitBy (fun A B => decide (A = B))).flatMap (splitInactive k)

private def runRoot (g : List (StrSym α)) : StrSym α :=
  if 2 ≤ g.length then StrSym.run (g.headD (.tuple [])) g.length else g.headD (.tuple [])

omit [DecidableEq α] in
private theorem splitInactive_flatten (k : ℕ) (g : List (StrSym α)) :
    (splitInactive k g).flatten = g := by
  cases g with
  | nil => rfl
  | cons A g =>
    simp only [splitInactive]
    split
    · simp
    · rw [← List.flatMap_def, List.flatMap_singleton']

omit [DecidableEq α] in
private theorem splitInactive_nonempty (k : ℕ) (g : List (StrSym α)) (hg : g ≠ []) :
    splitInactive k g ≠ [] := by
  intro h
  exact hg (by rw [← splitInactive_flatten k g, h]; rfl)

omit [DecidableEq α] in
private theorem splitInactive_head (k : ℕ) {g u : List (StrSym α)}
    (h : u ∈ (splitInactive k g).head?) : u.head? = g.head? := by
  cases g with
  | nil => simp [splitInactive] at h
  | cons A g =>
    simp only [splitInactive] at h
    split at h
    · simp at h
      subst u
      rfl
    · simp at h
      subst u
      rfl

omit [DecidableEq α] in
private theorem splitInactive_last (k : ℕ) {g u : List (StrSym α)}
    (h : u ∈ (splitInactive k g).getLast?) : u.getLast? = g.getLast? := by
  cases g with
  | nil => simp [splitInactive] at h
  | cons A g =>
    simp only [splitInactive] at h
    split at h
    · simp at h
      subst u
      rfl
    · rw [List.getLast?_map] at h
      obtain ⟨B, hB, rfl⟩ := Option.mem_map.mp h
      have he : (A :: g).getLast? = some B := hB
      simp [he]

open Classical in
private theorem runParts_is_split (k : ℕ) (w : List (StrSym α)) :
    runParts k w = w.splitBy (fun a b => decide (RunLink k a b)) := by
  let G := w.splitBy (fun A B : StrSym α => decide (A = B))
  let H := G.map (splitInactive k)
  let R := RunLink (α := α) k
  unfold runParts
  rw [List.flatMap_def]
  change H.flatten = _
  symm
  apply List.splitBy_eq_iff.mpr
  have hflat : H.flatten.flatten = w := by
    have h : H.flatten.flatten = G.flatten := by
      dsimp [H]
      induction G with
      | nil => rfl
      | cons g G ih => simp [List.flatten_append, splitInactive_flatten, ih]
    rw [h, List.flatten_splitBy]
  have hH (g : List (StrSym α)) (hg : g ∈ G) : g ≠ [] := List.ne_nil_of_mem_splitBy hg
  have hNil : [] ∉ H.flatten := by
    intro h
    obtain ⟨L, hL, hnil⟩ := List.mem_flatten.mp h
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hL
    cases g with
    | nil => exact (hH [] hg) rfl
    | cons A g =>
      by_cases ha : Active k A <;> simp [splitInactive, ha] at hnil
  refine ⟨hflat.symm, hNil, ?_, ?_⟩
  · intro g hg
    obtain ⟨L, hL, hg⟩ := List.mem_flatten.mp hg
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hL
    cases p with
    | nil => exact False.elim (hH [] hp rfl)
    | cons A p =>
      simp only [splitInactive] at hg
      split at hg
      next h =>
        simp only [List.mem_singleton] at hg
        subst g
        rw [List.isChain_iff_getElem]
        intro i hi
        have he₁ := group_eq_head hp (List.getElem_mem (show i < (A :: p).length by omega))
        have he₂ := group_eq_head hp (List.getElem_mem hi)
        simp [RunLink, he₁, he₂, h]
      next _ =>
        obtain ⟨B, _, rfl⟩ := List.mem_map.mp hg
        simp
  · have hne : [] ∉ H := by
      intro h
      obtain ⟨g, hg, he⟩ := List.mem_map.mp h
      exact splitInactive_nonempty k g (hH g hg) he
    have hc : H.flatten.IsChain (ChunksSeparated R) := by
      apply (List.isChain_flatten hne).mpr
      constructor
      · intro L hL
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hL
        cases g with
        | nil => exact False.elim (hH [] hg rfl)
        | cons A g =>
          simp only [splitInactive]
          split
          next _ => simp
          next hn =>
            rw [List.isChain_map, List.isChain_iff_getElem]
            intro i hi
            have he₁ := group_eq_head hg (List.getElem_mem (show i < (A :: g).length by omega))
            have he₂ := group_eq_head hg (List.getElem_mem hi)
            simp [ChunksSeparated, R, RunLink, he₁, he₂, hn]
      · apply (List.isChain_map _).mpr
        apply (List.isChain_getLast_head_splitBy (fun A B : StrSym α => decide (A = B)) w).imp
        intro g g' h u hu v hv A hA B hB hrel
        obtain ⟨ha, hb, hh⟩ := h
        have hA' : A ∈ g.getLast? := splitInactive_last k hu ▸ hA
        have hB' : B ∈ g'.head? := splitInactive_head k hv ▸ hB
        have hAe := List.getLast_of_mem_getLast? hA'
        have hBe := List.head_of_mem_head? hB'
        rw [hAe, hBe] at hh
        simp [hrel.1] at hh
    rw [List.isChain_iff_getElem] at hc ⊢
    intro i hi
    have hi' : i < H.flatten.length := by omega
    have hu : H.flatten[i] ≠ [] := fun he => hNil (he ▸ List.getElem_mem hi')
    have hv : H.flatten[i + 1] ≠ [] := fun he => hNil (he ▸ List.getElem_mem hi)
    exact ⟨hu, hv, decide_eq_false (hc i hi _ (List.getLast_mem_getLast? hu) _
      (List.head_mem_head? hv))⟩

private theorem runRound_as_parts (k : ℕ) (w : List (StrSym α)) :
    runRound k w = (runParts k w).map runRoot := by
  classical
  rw [runRound_as_flatMap, runParts, List.map_flatMap]
  apply List.flatMap_congr
  intro g hg
  cases g with
  | nil => simp [runPiece, splitInactive]
  | cons A g =>
    simp only [runPiece, splitInactive]
    by_cases h : Active k A
    · simp only [h, and_true, if_true, List.map_cons, List.map_nil, runRoot, List.headD_cons]
      split
      next _ => rfl
      next hh =>
        have : g = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hh; omega)
        subst g
        rfl
    · simp [h, List.map_map, Function.comp_def, runRoot]

private theorem fragments_prefix {β : Type} (w : List β) {L : List ℕ}
    (hs : L.Pairwise (· < ·)) {j : ℕ} (hj : j < L.length) :
    (((L.zip L.tail).take j).map (fun p => frag w p.1 p.2)).flatten =
      frag w (L.headD 0) L[j] := by
  induction L generalizing j with
  | nil => simp at hj
  | cons a L ih =>
    cases j with
    | zero => simp [frag]
    | succ j =>
      cases L with
      | nil => simp at hj
      | cons b L =>
        have hj' : j < (b :: L).length := Nat.lt_of_succ_lt_succ hj
        have hab : a < b := (List.pairwise_cons.mp hs).1 b (by simp)
        have htail := (List.pairwise_cons.mp hs).2
        have hbc : b ≤ (b :: L)[j] := by
          cases j with
          | zero => simp
          | succ j =>
            have hh : (b :: L)[j + 1] ∈ L := by simp
            exact ((List.pairwise_cons.mp htail).1 _ hh).le
        simp only [List.tail_cons, List.zip_cons_cons, List.take_succ_cons, List.map_cons,
          List.flatten_cons, List.headD_cons, List.getElem_cons_succ]
        have hh := ih htail hj'
        simp only [List.tail_cons, List.headD_cons] at hh
        rw [hh]
        exact frag_join w hab.le hbc

private theorem mem_unfolding [DecidableEq α] {w : List (StrSym α)} {A : StrSym α} :
    A ∈ StrSym.symsL w ↔ ∃ B ∈ w, A ∈ B.syms := by
  induction w with
  | nil => simp [StrSym.symsL]
  | cons B w ih => simp [StrSym.symsL, ih]

private theorem mem_own_unfolding [DecidableEq α] (A : StrSym α) : A ∈ A.syms := by
  cases A <;> simp [StrSym.syms]

omit [DecidableEq α] in
private theorem flatten_blocks (r : ℕ → Order α) (k : ℕ) (w : List (StrSym α)) :
    ((blockIntervals r k w).map (fun p => frag w p.1 p.2)).flatten = w := by
  let L := cuts r k w
  obtain ⟨tail, hL, hend⟩ := cuts_endpoints r k w
  have hnonempty : L ≠ [] := by simp [L, hL]
  have hpos := List.length_pos_of_ne_nil hnonempty
  have hj : L.length - 1 < L.length := by omega
  have hj' : (L.zip L.tail).length = L.length - 1 := by
    simp [List.length_zip, min_eq_right (Nat.sub_le _ _)]
  have he := fragments_prefix w (cuts_increasing r k w) hj
  change (((L.zip L.tail).take (L.length - 1)).map _).flatten = frag w (L.headD 0) _ at he
  have hh : L.headD 0 = 0 := by simp [L, hL]
  have ht : L[L.length - 1] = w.length := by
    rw [← List.getLast_eq_getElem hnonempty]
    simpa [L, hL] using hend
  have htake : (L.zip L.tail).take (L.length - 1) = L.zip L.tail := by
    rw [← hj', List.take_length]
  rw [htake, hh, ht] at he
  simpa [frag, blockIntervals, L] using he

private theorem round_symbol_history (r : Order α) (k : ℕ) (w : List (StrSym α)) (A : StrSym α) :
    A ∈ StrSym.symsL (DynStrings.round (fun _ => r) k w) ↔
      A ∈ DynStrings.round (fun _ => r) k w ∨ A ∈ StrSym.symsL w := by
  classical
  unfold DynStrings.round
  split
  · unfold runRound
    let G := w.splitBy (fun A B : StrSym α => decide (A = B))
    have hG : G.flatten = w := List.flatten_splitBy _ _
    let f (g : List (StrSym α)) : List (StrSym α) :=
      match g with
      | [] => []
      | B :: _ => if 2 ≤ g.length ∧ Active k B then [.run B g.length] else g
    change A ∈ StrSym.symsL (G.flatMap f) ↔ A ∈ G.flatMap f ∨ A ∈ StrSym.symsL w
    have hsub (g : List (StrSym α)) (hg : g ∈ G) : g.Sublist w :=
      hG ▸ List.sublist_flatten_of_mem hg
    have heq (B C : StrSym α) {g : List (StrSym α)} (hg : B :: g ∈ G) (hC : C ∈ B :: g) :
        C = B := by
      have hc : (B :: g).IsChain Eq := (List.isChain_of_mem_splitBy hg).imp (by simp)
      rcases List.mem_cons.mp hC with h | h
      · exact h
      · exact ((List.pairwise_cons.mp hc.pairwise).1 C h).symm
    constructor
    · intro hA
      obtain ⟨B, hB, hAB⟩ := mem_unfolding.mp hA
      obtain ⟨g, hg, hBg⟩ := List.mem_flatMap.mp hB
      cases g with
      | nil => simp [f] at hBg
      | cons C g =>
        simp only [f] at hBg
        split at hBg
        next _ =>
          simp only [List.mem_singleton] at hBg
          subst B
          rw [StrSym.syms, Finset.mem_insert] at hAB
          rcases hAB with h | h
          · exact Or.inl (h ▸ hB)
          · exact Or.inr (mem_unfolding.mpr ⟨C, (hsub _ hg).subset (by simp), h⟩)
        next _ => exact Or.inr (mem_unfolding.mpr ⟨B, (hsub _ hg).subset hBg, hAB⟩)
    · rintro (h | h)
      · exact mem_unfolding.mpr ⟨A, h, mem_own_unfolding A⟩
      obtain ⟨B, hB, hAB⟩ := mem_unfolding.mp h
      obtain ⟨g, hg, hBg⟩ := List.mem_flatten.mp (hG ▸ hB)
      cases g with
      | nil => simp at hBg
      | cons C g =>
        have he := heq C B hg hBg
        subst B
        by_cases ha : 2 ≤ g.length + 1 ∧ Active k C
        · exact mem_unfolding.mpr ⟨.run C (C :: g).length,
            List.mem_flatMap.mpr ⟨C :: g, hg, by dsimp [f]; rw [if_pos ha]; simp⟩,
            by simp [StrSym.syms, hAB]⟩
        · exact mem_unfolding.mpr ⟨C, List.mem_flatMap.mpr ⟨C :: g, hg, by dsimp [f]; rw [if_neg ha]; simp⟩, hAB⟩
  · unfold blockRound
    let L := blockIntervals (fun _ => r) k w
    let f (p : ℕ × ℕ) := if 2 ≤ p.2 - p.1 then [StrSym.tuple (frag w p.1 p.2)] else frag w p.1 p.2
    change A ∈ StrSym.symsL (L.flatMap f) ↔ A ∈ L.flatMap f ∨ A ∈ StrSym.symsL w
    constructor
    · intro hA
      obtain ⟨B, hB, hAB⟩ := mem_unfolding.mp hA
      obtain ⟨p, hp, hBp⟩ := List.mem_flatMap.mp hB
      simp only [f] at hBp
      split at hBp
      next _ =>
        simp only [List.mem_singleton] at hBp
        subst B
        rw [StrSym.syms, Finset.mem_insert] at hAB
        rcases hAB with h | h
        · exact Or.inl (h ▸ hB)
        obtain ⟨C, hC, hAC⟩ := mem_unfolding.mp h
        exact Or.inr (mem_unfolding.mpr ⟨C, mem_of_mem_frag hC, hAC⟩)
      next _ => exact Or.inr (mem_unfolding.mpr ⟨B, mem_of_mem_frag hBp, hAB⟩)
    · rintro (h | h)
      · exact mem_unfolding.mpr ⟨A, h, mem_own_unfolding A⟩
      obtain ⟨B, hB, hAB⟩ := mem_unfolding.mp h
      rw [← flatten_blocks (fun _ => r) k w] at hB
      obtain ⟨g, hg, hBg⟩ := List.mem_flatten.mp hB
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
      by_cases ha : 2 ≤ p.2 - p.1
      · exact mem_unfolding.mpr ⟨.tuple (frag w p.1 p.2),
          List.mem_flatMap.mpr ⟨p, hp, by simp [f, ha]⟩,
          Finset.mem_insert_of_mem (mem_unfolding.mpr ⟨B, hBg, hAB⟩)⟩
      · exact mem_unfolding.mpr ⟨B, List.mem_flatMap.mpr ⟨p, hp, by simpa [f, ha]⟩, hAB⟩

private theorem expansion_length_run (a : α) (n : ℕ) :
    (StrSym.run (.term a) n).len = n := by
  simp [StrSym.len, StrSym.val]

omit [DecidableEq α] in
private theorem ell_mono : Monotone ell := by
  intro i j hij
  unfold ell
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

private theorem runRound_append_paused (r : ℕ) (u v : List (StrSym α))
    (hp : LastPaused r u ∨ HeadPaused r v) :
    runRound r (u ++ v) = runRound r u ++ runRound r v := by
  classical
  rw [runRound_as_parts, runRound_as_parts, runRound_as_parts,
    runParts_is_split, runParts_is_split, runParts_is_split, ← List.map_append]
  apply congrArg (List.map runRoot)
  apply List.splitBy_append
  intro A hA B hB
  apply decide_eq_false
  rintro ⟨h, hact⟩
  rcases hp with hp | hp
  · obtain ⟨C, hC, hn⟩ := hp
    have he := Option.some.inj (hC.symm.trans (show u.getLast? = some A from hA))
    exact hn (he.symm ▸ hact)
  · obtain ⟨C, hC, hn⟩ := hp
    have he := Option.some.inj (hC.symm.trans (show v.head? = some B from hB))
    exact hn ((h.trans he.symm) ▸ hact)

private theorem round_append_paused {lt : ℕ → StrSym α → StrSym α → Prop}
    (hlt : IsOrderFamily lt) {r : ℕ} (hr : 2 ≤ r) (u v : List (StrSym α))
    (hp : LastPaused r u ∨ HeadPaused r v) :
    DynStrings.round lt r (u ++ v) = DynStrings.round lt r u ++ DynStrings.round lt r v := by
  by_cases ho : r % 2 = 1
  · simpa only [DynStrings.round, if_pos ho] using runRound_append_paused r u v hp
  · simpa only [DynStrings.round, if_neg ho] using
      blockRound_append lt hlt (Nat.even_iff.mpr (by omega)) hr u v hp

private theorem round_single (lt : ℕ → StrSym α → StrSym α → Prop)
    (r : ℕ) (A : StrSym α) : DynStrings.round lt r [A] = [A] := by
  unfold DynStrings.round
  split
  · exact runRound_single r A
  · exact blockRound_single lt r A

private theorem round_sealed {lt : ℕ → StrSym α → StrSym α → Prop} (hlt : IsOrderFamily lt)
    {r : ℕ} (hr : 2 ≤ r) (u w v : List (StrSym α)) {A B : StrSym α}
    (ha : ¬ Active r A) (hb : ¬ Active r B) :
    DynStrings.round lt r (u ++ [A] ++ w ++ [B] ++ v) =
      DynStrings.round lt r u ++ [A] ++ DynStrings.round lt r w ++ [B] ++
        DynStrings.round lt r v := by
  have ha₁ : LastPaused r (u ++ [A]) := ⟨A, by simp, ha⟩
  have ha₂ : HeadPaused r [A] := ⟨A, rfl, ha⟩
  have hb₁ : LastPaused r [B] := ⟨B, rfl, hb⟩
  have hb₂ : HeadPaused r ([B] ++ v) := ⟨B, by simp, hb⟩
  have hshape : u ++ [A] ++ w ++ [B] ++ v = (u ++ [A]) ++ (w ++ ([B] ++ v)) := by
    simp only [List.append_assoc]
  rw [hshape, round_append_paused hlt hr _ _ (Or.inl ha₁),
    round_append_paused hlt hr _ _ (Or.inr ha₂),
    round_append_paused hlt hr _ _ (Or.inr hb₂),
    round_append_paused hlt hr _ _ (Or.inl hb₁), round_single, round_single]
  simp only [List.append_assoc]

private theorem extend_sealed {lt : ℕ → StrSym α → StrSym α → Prop} (hlt : IsOrderFamily lt)
    {S T : List α} {A B : StrSym α} {K : ℕ} (hA : ell K < A.len) (hB : ell K < B.len)
    (hinit : ∃ u v, level lt T 1 = u ++ [A] ++ level lt S 1 ++ [B] ++ v) :
    ∀ k, 1 ≤ k → k ≤ K → ∃ u v, level lt T k = u ++ [A] ++ level lt S k ++ [B] ++ v := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact fun _ => hinit
  | succ k hk ih =>
    intro hK
    obtain ⟨u, v, huv⟩ := ih ((Nat.le_succ k).trans hK)
    have ha : ¬ Active (k + 1) A := not_le_of_gt ((ell_mono hK).trans_lt hA)
    have hb : ¬ Active (k + 1) B := not_le_of_gt ((ell_mono hK).trans_lt hB)
    refine ⟨DynStrings.round lt (k + 1) u, DynStrings.round lt (k + 1) v, ?_⟩
    change DynStrings.round lt (k + 1) (level lt T k) = _
    rw [huv, round_sealed hlt (by omega) u _ v ha hb]
    rfl

private theorem kappa_pos (n : ℕ) : 1 ≤ kappa n := by
  have hx : (1 : ℝ) < 4 * max 2 (n : ℝ) := by
    have h : (2 : ℝ) ≤ max 2 (n : ℝ) := le_max_left _ _
    linarith
  have h : 0 < ⌈Real.logb (4 / 3) (4 * max 2 (n : ℝ))⌉₊ :=
    Nat.lt_ceil.mpr (by simpa only [Nat.cast_zero] using Real.logb_pos (by norm_num : (1 : ℝ) < 4/3) hx)
  unfold kappa
  omega

private theorem kappa_mono : Monotone kappa := by
  intro m n h
  unfold kappa
  apply Nat.mul_le_mul_left
  apply Nat.ceil_mono
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_left (max_le_max_left 2 (by exact_mod_cast h)) (by norm_num))

private theorem ell_kappa_lt {n : ℕ} (hn : 0 < n) : ell (kappa n) < (8 * n : ℕ) := by
  let b : ℝ := 4 / 3
  let x : ℝ := 4 * max 2 (n : ℝ)
  let t := ⌈Real.logb b x⌉₊
  have hb : 1 < b := by norm_num [b]
  have hx : 1 ≤ x := by dsimp [x]; have := le_max_left (2 : ℝ) (n : ℝ); linarith
  have hceil := Nat.ceil_lt_add_one (Real.logb_nonneg hb hx)
  change (t : ℝ) < Real.logb b x + 1 at hceil
  have hl : ell (kappa n) = b ^ ((t : ℤ) - 1) := by
    unfold ell
    change b ^ ((((2 * t + 1) / 2 : ℕ) : ℤ) - 1) = _
    rw [show (2 * t + 1) / 2 = t by omega]
  have hreal : ell (kappa n) < x := by
    rw [hl, ← Real.rpow_intCast]
    apply (Real.lt_logb_iff_rpow_lt hb (by linarith)).1
    push_cast
    linarith only [hceil]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx' : x ≤ (8 * n : ℕ) := by
    dsimp [x]
    push_cast
    have hbnd : max 2 (n : ℝ) ≤ 2 * (n : ℝ) := max_le (by linarith) (by linarith)
    linarith only [hbnd]
  exact hreal.trans_le hx'

private theorem grammar_of_level_subset (lt : ℕ → StrSym α → StrSym α → Prop)
    (T : List α) {k l : ℕ} (hkl : k ≤ l) :
    StrSym.symsL (level lt T k) ⊆ StrSym.symsL (level lt T l) := by
  induction l, hkl using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ i _ ih =>
    apply ih.trans
    intro A hA
    have hh := (round_symbol_history (lt (i + 1)) (i + 1) (level lt T i) A).mpr (Or.inr hA)
    exact hh

end Padding

section PaddedText

private def padPiece (a b : ℕ) (X : List ℕ) : List ℕ :=
  List.replicate (8 * X.length) a ++ X ++ List.replicate (8 * X.length) b

private def padded (a b : ℕ) (xs : List (List ℕ)) : List ℕ := xs.flatMap (padPiece a b)

private theorem replicate_ends {β : Type} (a : β) {n : ℕ} (hn : 0 < n) :
    (List.replicate n a).head? = some a ∧ (List.replicate n a).getLast? = some a := by
  cases n with
  | zero => omega
  | succ n =>
    constructor
    · simp [List.replicate_succ]
    · rw [List.getLast?_eq_getElem?]
      simp [List.getElem?_replicate]

private theorem padPiece_ends (a b : ℕ) {X : List ℕ} (hn : X ≠ []) :
    (padPiece a b X).head? = some a ∧ (padPiece a b X).getLast? = some b := by
  have hn' := List.length_pos_of_ne_nil hn
  have hm : 0 < 8 * X.length := by omega
  simp [padPiece, (replicate_ends a hm).1, (replicate_ends b hm).2]

private theorem padded_head (a b : ℕ) {xs : List (List ℕ)} (hne : ∀ X ∈ xs, X ≠ []) :
    ∀ x ∈ (padded a b xs).head?, x = a := by
  cases xs with
  | nil => simp [padded]
  | cons X xs =>
    have hp := (padPiece_ends a b (hne X (by simp))).1
    simp [padded, hp, eq_comm]

private theorem padded_last (a b : ℕ) {xs : List (List ℕ)} (hne : ∀ X ∈ xs, X ≠ []) :
    ∀ x ∈ (padded a b xs).getLast?, x = b := by
  induction xs with
  | nil => simp [padded]
  | cons X xs ih =>
    have hs := ih (fun Z hZ => hne Z (by simp [hZ]))
    have hp := (padPiece_ends a b (hne X (by simp))).2
    intro x hx
    change x ∈ (padPiece a b X ++ padded a b xs).getLast? at hx
    rw [List.getLast?_append, hp] at hx
    cases h : (padded a b xs).getLast? with
    | none => simpa [h, eq_comm] using hx
    | some c =>
      have he : x = c := by simpa [h, eq_comm] using hx
      exact he.trans (hs c h)

private theorem level_one_append (lt : ℕ → Order ℕ) (U V : List ℕ)
    (h : ∀ a ∈ U.getLast?, ∀ b ∈ V.head?, a ≠ b) :
    level lt (U ++ V) 1 = level lt U 1 ++ level lt V 1 := by
  simp only [level, DynStrings.round, if_pos (by decide : (1 : ℕ) % 2 = 1), List.map_append]
  apply runRound_append
  intro A hA B hB
  rw [List.getLast?_map] at hA
  rw [List.head?_map] at hB
  obtain ⟨a, ha, rfl⟩ := Option.mem_map.mp hA
  obtain ⟨b, hb, rfl⟩ := Option.mem_map.mp hB
  exact fun he => h a ha b hb (StrSym.term.inj he)

private theorem level_one_pad (lt : ℕ → Order ℕ) (a : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    level lt (List.replicate n a) 1 = [.run (.term a) n] := by
  simp only [level, DynStrings.round, if_pos (by decide : (1 : ℕ) % 2 = 1), List.map_replicate]
  exact runRound_replicate 1 n (.term a) hn (by norm_num [Active, StrSym.len, StrSym.val, ell])

private theorem initial_pad_embedding (lt : ℕ → Order ℕ) {a b : ℕ} (hab : a ≠ b)
    {xs ys : List (List ℕ)} {X : List ℕ}
    (hxs : ∀ Z ∈ xs, Z ≠ []) (hys : ∀ Z ∈ ys, Z ≠ []) (hX : X ≠ [])
    (ha : a ∉ X) (hb : b ∉ X) :
    ∃ u v, level lt (padded a b (xs ++ X :: ys)) 1 =
      u ++ [.run (.term a) (8 * X.length)] ++ level lt X 1 ++ [.run (.term b) (8 * X.length)] ++ v := by
  let m := 8 * X.length
  let U := padded a b xs
  let V := padded a b ys
  let P := List.replicate m a
  let Q := List.replicate m b
  have hpos := List.length_pos_of_ne_nil hX
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hshape : padded a b (xs ++ X :: ys) = U ++ (P ++ (X ++ (Q ++ V))) := by
    simp [padded, U, V, P, Q, padPiece, m, List.flatMap_append, List.append_assoc]
  have hP := replicate_ends a (show 0 < m by omega)
  have hQ := replicate_ends b (show 0 < m by omega)
  have h₁ : ∀ x ∈ U.getLast?, ∀ y ∈ (P ++ (X ++ (Q ++ V))).head?, x ≠ y := by
    intro x hx y hy
    have hx' : x = b := padded_last a b hxs _ hx
    have hy' : y = a := by simpa [P, hP.1, eq_comm] using hy
    exact fun he => hab (hy'.symm.trans (he.symm.trans hx'))
  have h₂ : ∀ x ∈ P.getLast?, ∀ y ∈ (X ++ (Q ++ V)).head?, x ≠ y := by
    intro x hx y hy he
    have hx' : x = a := by simpa [P, hP.2, eq_comm] using hx
    have hy' : y ∈ X.head? := by
      have hsome : X.head?.isSome := by rw [List.isSome_head?]; exact hX
      simpa only [List.head?_append, Option.or_of_isSome hsome] using hy
    exact ha (hx' ▸ he.symm ▸ List.mem_of_mem_head? hy')
  have h₃ : ∀ x ∈ X.getLast?, ∀ y ∈ (Q ++ V).head?, x ≠ y := by
    intro x hx y hy he
    have hy' : y = b := by simpa [Q, hQ.1, eq_comm] using hy
    exact hb (hy' ▸ he ▸ List.mem_of_mem_getLast? hx)
  have h₄ : ∀ x ∈ Q.getLast?, ∀ y ∈ V.head?, x ≠ y := by
    intro x hx y hy
    have hx' : x = b := by simpa [Q, hQ.2, eq_comm] using hx
    have hy' : y = a := padded_head a b hys _ hy
    exact fun he => hab (hy'.symm.trans (he.symm.trans hx'))
  refine ⟨level lt U 1, level lt V 1, ?_⟩
  rw [hshape, level_one_append lt _ _ h₁, level_one_append lt _ _ h₂,
    level_one_append lt _ _ h₃, level_one_append lt _ _ h₄,
    level_one_pad lt a hm, level_one_pad lt b hm]
  simp only [List.append_assoc, m]

private theorem padded_grammar (lt : ℕ → Order ℕ) (hlt : IsOrderFamily lt)
    {a b : ℕ} (hab : a ≠ b) (xs : List (List ℕ)) (hne : ∀ X ∈ xs, X ≠ [])
    (ha : ∀ X ∈ xs, a ∉ X) (hb : ∀ X ∈ xs, b ∉ X)
    {X : List ℕ} (hX : X ∈ xs) :
    grammar lt X ⊆ grammar lt (padded a b xs) := by
  obtain ⟨U, V, h⟩ := List.append_of_mem hX
  have hU (S : List ℕ) (hS : S ∈ U) : S ≠ [] := hne S (h ▸ List.mem_append_left _ hS)
  have hV (S : List ℕ) (hS : S ∈ V) : S ≠ [] := hne S (h ▸ List.mem_append_right _ (by simp [hS]))
  have hinit := initial_pad_embedding lt hab hU hV (hne X hX) (ha X hX) (hb X hX)
  rw [← h] at hinit
  let k := kappa X.length
  have hpos := List.length_pos_of_ne_nil (hne X hX)
  have hA : ell k < (StrSym.run (.term a) (8 * X.length)).len := by
    rw [expansion_length_run]
    exact ell_kappa_lt hpos
  have hB : ell k < (StrSym.run (.term b) (8 * X.length)).len := by
    rw [expansion_length_run]
    exact ell_kappa_lt hpos
  obtain ⟨u, v, huv⟩ := extend_sealed hlt hA hB hinit k (kappa_pos _) le_rfl
  have hlen : X.length ≤ (padded a b xs).length := by
    rw [h, padded, List.flatMap_append, List.flatMap_cons, List.length_append, List.length_append]
    unfold padPiece
    simp only [List.length_append] at *
    omega
  intro D hD
  have hDi : D ∈ StrSym.symsL (level lt (padded a b xs) k) := by
    obtain ⟨A, hAm, hAD⟩ := mem_unfolding.mp hD
    rw [huv]
    change A ∈ level lt X k at hAm
    exact mem_unfolding.mpr ⟨A, by simp [hAm], hAD⟩
  exact grammar_of_level_subset lt _ (kappa_mono hlen) hDi

end PaddedText

section PaddingCounts

private theorem mem_subs_iff {r : ℕ} {X Y : List ℕ} :
    Y ∈ subs r X ↔ ∃ i, i + r ≤ X.length ∧ frag X i (i + r) = Y := by
  simp only [subs, List.mem_toFinset, List.mem_map, List.mem_range]
  exact exists_congr (fun i => and_congr_left' (by omega))

private def crossing (r : ℕ) (U V : List ℕ) : Finset (List ℕ) :=
  (Finset.Ico (U.length + 1 - r) U.length).image (fun i => frag (U ++ V) i (i + r))

private theorem crossing_card (r : ℕ) (U V : List ℕ) :
    (crossing r U V).card ≤ r - 1 := by
  unfold crossing
  apply Finset.card_image_le.trans
  rw [Nat.card_Ico]
  omega

private theorem subs_append_subset (r : ℕ) (U V : List ℕ) :
    subs r (U ++ V) ⊆ (subs r U ∪ subs r V) ∪ crossing r U V := by
  intro X hX
  obtain ⟨i, hi, h⟩ := mem_subs_iff.mp hX
  simp only [List.length_append] at hi
  by_cases hU : i + r ≤ U.length
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_subs_iff.mpr
      ⟨i, hU, (frag_left_append U V (by omega) hU).symm.trans h⟩))
  · by_cases hV : U.length ≤ i
    · let j := i - U.length
      have hj : U.length + j = i := by dsimp [j]; omega
      have hj' : U.length + (j + r) = i + r := by omega
      have hfrag := frag_right_append U V j (j + r)
      rw [hj, hj'] at hfrag
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_subs_iff.mpr
        ⟨j, by omega, hfrag.symm.trans h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, h⟩)

private theorem sdiff_append_card (r : ℕ) (U V : List ℕ) (F : Finset (List ℕ)) :
    (subs r (U ++ V) \ F).card ≤ (subs r U \ F).card + (subs r V \ F).card + (r - 1) := by
  have hsub : subs r (U ++ V) \ F ⊆ (subs r U \ F ∪ subs r V \ F) ∪ crossing r U V := by
    intro Z hZ
    have ⟨hm, hn⟩ := Finset.mem_sdiff.mp hZ
    rcases Finset.mem_union.mp (subs_append_subset r U V hm) with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, hn⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h, hn⟩))
    · exact Finset.mem_union_right _ h
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (add_le_add (Finset.card_union_le _ _) (crossing_card r U V)))

private theorem subs_replicate_subset (r n a : ℕ) :
    subs r (List.replicate n a) ⊆ {List.replicate r a} := by
  intro Z hZ
  obtain ⟨i, hi, rfl⟩ := mem_subs_iff.mp hZ
  simp only [List.length_replicate] at hi
  simp [frag, min_eq_left (show r ≤ n - i by omega)]

private theorem padded_novel (r a b : ℕ) (W : Multiset (List ℕ)) {xs : List (List ℕ)}
    (hxs : ∀ X ∈ xs, X ∈ W) :
    (subs r (padded a b xs) \ (subsColl r W ∪ {List.replicate r a, List.replicate r b})).card
      ≤ 3 * xs.length * (r - 1) := by
  classical
  let F : Finset (List ℕ) := subsColl r W ∪ {List.replicate r a, List.replicate r b}
  induction xs with
  | nil =>
    by_cases h : r = 0
    · subst r
      simp [padded, subs, frag, F]
    · have hn : 1 - r = 0 := by omega
      simp [padded, subs, hn]
  | cons X xs ih =>
    have hX : (subs r X \ F).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro Z hZ
      obtain ⟨hZ, hn⟩ := Finset.mem_sdiff.mp hZ
      exact hn (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨X, Multiset.mem_toFinset.mpr (hxs X (by simp)), hZ⟩))
    have hp (c : ℕ) (hc : c = a ∨ c = b) : (subs r (List.replicate (8 * X.length) c) \ F).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro Z hZ
      obtain ⟨hZ, hn⟩ := Finset.mem_sdiff.mp hZ
      have h := Finset.mem_singleton.mp (subs_replicate_subset _ _ _ hZ)
      exact hn (Finset.mem_union_right _ (by rcases hc with rfl | rfl <;> simp [h]))
    have htail := ih (fun X hX => hxs X (List.mem_cons_of_mem _ hX))
    change (subs r (padded a b xs) \ F).card ≤ 3 * xs.length * (r - 1) at htail
    have hpart := sdiff_append_card r (List.replicate (8 * X.length) a ++ X)
      (List.replicate (8 * X.length) b) F
    have hleft := sdiff_append_card r (List.replicate (8 * X.length) a) X F
    rw [hp _ (Or.inl rfl), hX, zero_add, zero_add] at hleft
    rw [hp _ (Or.inr rfl), add_zero] at hpart
    have hxpart : (subs r (padPiece a b X) \ F).card ≤ 2 * (r - 1) := by
      exact hpart.trans (by omega)
    change (subs r (padPiece a b X ++ padded a b xs) \ F).card ≤ 3 * (xs.length + 1) * (r - 1)
    exact (sdiff_append_card r _ _ F).trans (by
      have hmul : 3 * (xs.length + 1) * (r - 1) = 3 * xs.length * (r - 1) + 3 * (r - 1) := by ring
      omega)

private theorem padded_count (r a b : ℕ) (W : Multiset (List ℕ)) :
    dsub r (padded a b W.toList) ≤ dColl r W + 2 + 3 * W.card * (r - 1) := by
  classical
  let F : Finset (List ℕ) := subsColl r W ∪ {List.replicate r a, List.replicate r b}
  let T := padded a b W.toList
  have hf : F.card ≤ dColl r W + 2 := by
    have h := Finset.card_union_le (subsColl r W) ({List.replicate r a, List.replicate r b} : Finset (List ℕ))
    exact h.trans (Nat.add_le_add_left (Finset.card_le_two) _)
  have hnov : (subs r T \ F).card ≤ 3 * W.card * (r - 1) := by
    simpa [T, F] using padded_novel r a b W (xs := W.toList) (fun _ h => Multiset.mem_toList.mp h)
  have hpart : (subs r T).card = (subs r T \ F).card + (subs r T ∩ F).card :=
    (Finset.card_sdiff_add_card_inter _ _).symm
  change (subs r T).card ≤ _
  rw [hpart]
  have hF' := (Finset.card_le_card (Finset.inter_subset_right : subs r T ∩ F ⊆ F)).trans hf
  omega

private theorem coll_ratio_le (W : Multiset (List ℕ)) {r : ℕ} (hr : 1 ≤ r) :
    (dColl r W : ℝ) / r ≤ deltaColl W := by
  let N := (W.map List.length).sup
  by_cases h : r ≤ N
  · exact Finset.le_sup' (s := Finset.Icc 1 (max 1 N)) (fun j => (dColl j W : ℝ) / j)
      (b := r) (Finset.mem_Icc.mpr ⟨hr, h.trans (le_max_right _ _)⟩)
  · have hzero : subsColl r W = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro Z hZ
      obtain ⟨Y, hm, hZ⟩ := Finset.mem_biUnion.mp hZ
      obtain ⟨i, hi, _⟩ := mem_subs_iff.mp hZ
      have hl : Y.length ≤ N :=
        Multiset.le_sup (Multiset.mem_map.mpr ⟨Y, Multiset.mem_toFinset.mp hm, rfl⟩)
      omega
    rw [dColl, hzero, Finset.card_empty, Nat.cast_zero, zero_div]
    exact maxRatio_nonneg _ _

private theorem padded_delta (a b : ℕ) {W : Multiset (List ℕ)} (hne : W ≠ 0) :
    delta (padded a b W.toList) ≤ 4 * DeltaColl W := by
  let T := padded a b W.toList
  have hq : 1 ≤ W.card := Multiset.card_pos.mpr hne
  have hq' : (1 : ℝ) ≤ W.card := by exact_mod_cast hq
  unfold delta maxRatio
  apply Finset.sup'_le
  intro r hr
  have hr₁ := (Finset.mem_Icc.mp hr).1
  have hr₀ : 0 < (r : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hr₁
  have hd : dsub r T ≤ dColl r W + 3 * W.card * r := by
    have ht := padded_count r a b W
    have hr' : r - 1 + 1 = r := by omega
    have hh : 3 * W.card * (r - 1) + 3 * W.card = 3 * W.card * r := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, hr']
    dsimp [T]
    omega
  have hd' : (dsub r T : ℝ) ≤ (dColl r W : ℝ) + 3 * (W.card : ℝ) * (r : ℝ) := by exact_mod_cast hd
  calc
    _ ≤ ((dColl r W : ℝ) + 3 * (W.card : ℝ) * (r : ℝ)) / r :=
      div_le_div_of_nonneg_right hd' hr₀.le
    _ = (dColl r W : ℝ) / r + 3 * W.card := by rw [add_div, mul_div_cancel_right₀ _ hr₀.ne']
    _ ≤ 4 * DeltaColl W := by
      have hδ := coll_ratio_le W hr₁
      have hδ' : deltaColl W ≤ DeltaColl W := le_max_right _ _
      have hq'' : (W.card : ℝ) ≤ DeltaColl W := le_max_left _ _
      linarith only [hδ, hδ', hq'']

end PaddingCounts

private theorem lg_mul_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    lg (x * y) ≤ lg x + lg y := by
  have hmax : max 2 (x * y) ≤ max 2 x * max 2 y := by
    apply max_le
    · have h := mul_le_mul (le_max_left 2 x) (le_max_left 2 y) (by norm_num) (by positivity)
      linarith
    · exact mul_le_mul (le_max_right 2 x) (le_max_right 2 y) hy (by positivity)
  unfold lg
  rw [← Real.logb_mul (by positivity) (by positivity)]
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hmax

private theorem numeric_lg_le {x n : ℝ} (hn : Real.rpow 2 n ≥ 2) (hx : x ≤ Real.rpow 2 n) :
    lg x ≤ n := by
  unfold lg
  rw [← Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (x := n)]
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (max_le hn hx)

private theorem lg_17_le : lg 17 ≤ 5 := by
  have hr : Real.rpow 2 5 = (2 : ℝ) ^ (5 : ℕ) := Real.rpow_natCast 2 5
  exact numeric_lg_le (n := 5) (by rw [hr]; norm_num) (by rw [hr]; norm_num)

private theorem lg_6_le : lg 6 ≤ 3 := by
  have hr : Real.rpow 2 3 = (2 : ℝ) ^ (3 : ℕ) := Real.rpow_natCast 2 3
  exact numeric_lg_le (n := 3) (by rw [hr]; norm_num) (by rw [hr]; norm_num)

private theorem lg_34_le : lg 34 ≤ 6 := by
  have hr : Real.rpow 2 6 = (2 : ℝ) ^ (6 : ℕ) := Real.rpow_natCast 2 6
  exact numeric_lg_le (n := 6) (by rw [hr]; norm_num) (by rw [hr]; norm_num)

private theorem small_x_lg_inv {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) :
    x * lg (1 / x) ≤ 4 := by
  have hi : 1 ≤ 1 / x := (le_div_iff₀ hx).2 (by simpa using hx₁)
  have hxM : max 2 (1 / x) ≤ 2 * (1 / x) := max_le (by linarith) (by linarith)
  have hln : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog : Real.log (max 2 (1 / x)) ≤ 2 * (1 / x) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < max 2 (1 / x) by positivity)
    linarith only [h, hxM]
  have hlg : lg (1 / x) ≤ 4 * (1 / x) := by
    unfold lg Real.logb
    apply (div_le_iff₀ (Real.log_pos (by norm_num))).mpr
    nlinarith only [hlog, mul_le_mul_of_nonneg_left hln (show 0 ≤ 4 * (1 / x) by positivity)]
  calc
    _ ≤ x * (4 * (1 / x)) := mul_le_mul_of_nonneg_left hlg hx.le
    _ = _ := by field_simp

private theorem tau_at_scaled_length {l t η : ℝ} (hl : 0 ≤ l) (ht : t ≤ 17 * l)
    (hη : 0 < η) (hη₁ : η < 1) : tau t η ≤ 6 * tau l η := by
  let b := lg l
  let d := lg t
  let s := Real.logb 2 (1 / η)
  have hb : 1 ≤ b := lg_lower l
  have hd : 1 ≤ d := lg_lower t
  have hd' : d ≤ 6 * b := calc
    _ ≤ lg (17 * l) := lg_mono ht
    _ ≤ lg 17 + lg l := lg_mul_le (by norm_num) hl
    _ ≤ _ := by linarith only [lg_17_le, hb]
  have hs : 0 ≤ s := Real.logb_nonneg (by norm_num) ((le_div_iff₀ hη).2 (by linarith))
  have hq : (s / b) / 6 ≤ s / d := by
    rw [div_div, mul_comm b 6]
    exact div_le_div_of_nonneg_left hs (by linarith) hd'
  have hden : lg (s / b) ≤ 4 * lg (s / d) := calc
    _ = lg (6 * ((s / b) / 6)) := by congr 1; ring
    _ ≤ lg 6 + lg ((s / b) / 6) := lg_mul_le (by norm_num) (by positivity)
    _ ≤ _ := by linarith only [lg_6_le, lg_mono hq, lg_lower (s / d)]
  have hfrac : s / lg (s / d) ≤ 6 * (s / lg (s / b)) := calc
    _ = (6 * s) / (6 * lg (s / d)) := by ring
    _ ≤ (6 * s) / lg (s / b) := by
      exact div_le_div_of_nonneg_left (by positivity)
        ((by norm_num : (0 : ℝ) < 1).trans_le (lg_lower _))
        (hden.trans (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 6)
          ((by norm_num : (0 : ℝ) ≤ 1).trans (lg_lower (s / d)))))
    _ = _ := by rw [mul_div_assoc]
  change d + s / lg (s / d) ≤ 6 * (b + s / lg (s / b))
  linarith only [hd', hfrac]

private theorem padded_lengths (a b : ℕ) (W : Multiset (List ℕ)) (hne : ∀ X ∈ W, X ≠ []) :
    LColl W ≤ (padded a b W.toList).length ∧ (padded a b W.toList).length ≤ 17 * LColl W := by
  have auxiliary (xs : List (List ℕ)) (h : ∀ X ∈ xs, X ≠ []) :
      (xs.map (fun X => X.length + 1)).sum ≤ (padded a b xs).length ∧
      (padded a b xs).length ≤ 17 * (xs.map (fun X => X.length + 1)).sum := by
    induction xs with
    | nil => simp [padded]
    | cons X xs ih =>
      obtain ⟨h₁, h₂⟩ := ih (fun Z hz => h Z (List.mem_cons_of_mem _ hz))
      have ep : (padPiece a b X).length = 17 * X.length := by
        simp [padPiece]
        omega
      have hpos := List.length_pos_of_ne_nil (h X (by simp))
      simp only [padded, List.flatMap_cons, List.length_append, ep, List.map_cons, List.sum_cons]
      change _ ≤ 17 * X.length + (padded a b xs).length ∧
        17 * X.length + (padded a b xs).length ≤ _
      omega
  have hL : LColl W = (W.toList.map (fun X => X.length + 1)).sum := by
    unfold LColl
    rw [← Multiset.coe_toList W, Multiset.map_coe, Multiset.sum_coe]
    simp
  rw [hL]
  exact auxiliary W.toList (fun X hX => hne _ (Multiset.mem_toList.mp hX))

private theorem LColl_ge_two {W : Multiset (List ℕ)} (hW : W ≠ 0) (hne : ∀ X ∈ W, X ≠ []) :
    2 ≤ LColl W := by
  obtain ⟨X, hX⟩ := Multiset.exists_mem_of_ne_zero hW
  have hmem : X.length + 1 ∈ W.map (fun X => X.length + 1) := Multiset.mem_map.mpr ⟨X, hX, rfl⟩
  exact (by have := List.length_pos_of_ne_nil (hne X hX); omega : 2 ≤ X.length + 1).trans
    (Multiset.le_sum_of_mem hmem)

private theorem padded_Dspace {W : Multiset (List ℕ)} (hW : W ≠ 0) (hne : ∀ X ∈ W, X ≠ [])
    {a b : ℕ} (hσ : 2 ≤ sigmaColl W) (hσt : 2 ≤ sigma (padded a b W.toList)) :
    Dspace (padded a b W.toList) ≤ 32 * DColl W := by
  let T := padded a b W.toList
  let L : ℝ := LColl W
  let n : ℝ := T.length
  let d := DeltaColl W
  let x := delta T / d
  let y := L * Real.logb 2 (sigmaColl W) / (d * Real.logb 2 L)
  have hq : (1 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast Multiset.card_pos.mpr hW
  have hd : 0 < d := (by norm_num : (0 : ℝ) < 1).trans_le (hq.trans (le_max_left _ _))
  have hδ : 0 < delta T :=
    (by norm_num : (0 : ℝ) < 2).trans_le ((by exact_mod_cast hσt : (2 : ℝ) ≤ sigma T).trans (sigma_le_delta T))
  have hx : 0 < x := div_pos hδ hd
  have hx' : x ≤ 4 := (div_le_iff₀ hd).2 (by rw [mul_comm]; simpa only [T, d, mul_comm] using padded_delta a b hW)
  have hxδ : d * x = delta T := by dsimp [x]; field_simp
  obtain ⟨hL, hn⟩ := padded_lengths a b W hne
  have hL' : L ≤ n := by
    dsimp [L, n, T]
    exact_mod_cast hL
  have hn' : n ≤ 17 * L := by
    dsimp [L, n, T]
    exact_mod_cast hn
  have hL₂ : 2 ≤ L := by
    dsimp [L]
    exact_mod_cast LColl_ge_two hW hne
  have hlog (z : ℝ) (hz : 2 ≤ z) : 1 ≤ Real.logb 2 z := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hz
  have hlogL := hlog L hL₂
  have hlogn := hlog n (hL₂.trans hL')
  have hlogσ := hlog (sigmaColl W) (by exact_mod_cast hσ)
  have hy : 0 < y := by dsimp [y]; positivity
  have hsigma : (sigma T : ℝ) ≤ 2 * (sigmaColl W : ℝ) := by
    have h := padded_count 1 a b W
    have hu : sigma T ≤ sigmaColl W + 2 := by simpa [T, sigma, sigmaColl] using h
    exact_mod_cast (show sigma T ≤ 2 * sigmaColl W by omega)
  have hlogs : Real.logb 2 (sigma T) ≤ 2 * Real.logb 2 (sigmaColl W) := calc
    _ ≤ Real.logb 2 (2 * (sigmaColl W : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two hσt) hsigma
    _ = 1 + Real.logb 2 (sigmaColl W) := by
      rw [Real.logb_mul (by norm_num) (by exact_mod_cast (show sigmaColl W ≠ 0 by omega)),
        Real.logb_self_eq_one (by norm_num)]
    _ ≤ _ := by linarith
  have hlogmono : Real.logb 2 L ≤ Real.logb 2 n :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hL'
  have hratio : n * Real.logb 2 (sigma T) / (delta T * Real.logb 2 n) ≤ 34 * y / x := by
    have hσ₀ : 0 ≤ Real.logb 2 (sigma T) := by
      have := hlog (sigma T) (by exact_mod_cast hσt)
      linarith
    have hnum : n * Real.logb 2 (sigma T) ≤ 34 * L * Real.logb 2 (sigmaColl W) := by
      calc
        _ ≤ (17 * L) * (2 * Real.logb 2 (sigmaColl W)) :=
          mul_le_mul hn' hlogs hσ₀ (by positivity)
        _ = _ := by ring
    have hden : delta T * Real.logb 2 L ≤ delta T * Real.logb 2 n :=
      mul_le_mul_of_nonneg_left hlogmono hδ.le
    calc
      _ ≤ (34 * L * Real.logb 2 (sigmaColl W)) / (delta T * Real.logb 2 L) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden |>
          (fun h => (div_le_div_of_nonneg_right hnum (by positivity)).trans h)
      _ = _ := by dsimp [x, y]; field_simp
  have h34 : lg (34 * y) ≤ 7 * lg y := by
    have hm := lg_mul_le (x := 34) (y := y) (by norm_num) hy.le
    linarith only [hm, lg_34_le, lg_lower y]
  have hbound : x * lg (34 * y / x) ≤ 32 * lg y := by
    by_cases hx₁ : 1 ≤ x
    · have hratio : 34 * y / x ≤ 34 * y := div_le_self (by positivity) hx₁
      calc
        _ ≤ 4 * (7 * lg y) :=
          mul_le_mul hx' ((lg_mono hratio).trans h34)
            ((by norm_num : (0 : ℝ) ≤ 1).trans (lg_lower _)) (by norm_num)
        _ ≤ _ := by linarith [lg_lower y]
    · have h := small_x_lg_inv hx (le_of_not_ge hx₁)
      have hl : lg (34 * y / x) ≤ lg (34 * y) + lg (1 / x) := by
        simpa only [div_eq_mul_inv, one_mul] using
          (lg_mul_le (x := 34 * y) (y := 1 / x) (by positivity) (by positivity))
      have hlog₀ : 0 ≤ lg (34 * y) := (by norm_num : (0 : ℝ) ≤ 1).trans (lg_lower _)
      have hx1 : x * lg (34 * y) ≤ lg (34 * y) :=
        mul_le_of_le_one_left hlog₀ (le_of_not_ge hx₁)
      have hmul := mul_le_mul_of_nonneg_left hl hx.le
      rw [mul_add] at hmul
      linarith only [hmul, hx1, h, h34, lg_lower y]
  have hleft : Dspace T ≤ d * (x * lg (34 * y / x)) := calc
    _ ≤ delta T * lg (34 * y / x) := mul_le_mul_of_nonneg_left (lg_mono hratio) hδ.le
    _ = _ := by rw [← mul_assoc, hxδ]
  have hright : DColl W = d * lg y := by rw [DColl, if_neg hW]
  calc
    _ ≤ d * (x * lg (34 * y / x)) := hleft
    _ ≤ d * (32 * lg y) := mul_le_mul_of_nonneg_left hbound hd.le
    _ = _ := by rw [hright]; ring

private theorem singleton_subs {X : List ℕ} {a : ℕ} (ha : a ∈ X) :
    [a] ∈ subs 1 X := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem ha
  refine mem_subs_iff.mpr ⟨i, by omega, ?_⟩
  simp [frag, List.take_one_drop_eq_of_lt_length hi, he]

private theorem singleton_coll {W : Multiset (List ℕ)} {X : List ℕ} {a : ℕ}
    (hX : X ∈ W) (ha : a ∈ X) : [a] ∈ subsColl 1 W :=
  Finset.mem_biUnion.mpr ⟨X, Multiset.mem_toFinset.mpr hX, singleton_subs ha⟩

private theorem grammar_replicate (lt : ℕ → Order ℕ) (a n : ℕ) (hn : 0 < n) :
    grammar lt (List.replicate n a) ⊆ {StrSym.term a, StrSym.run (.term a) n} := by
  have hstay (X : List ℕ) (A : StrSym ℕ) (hA : level lt X 1 = [A]) :
      ∀ k, 1 ≤ k → level lt X k = [A] := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hA
    | succ k _ ih =>
      rw [level, ih]
      exact round_single lt _ _
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      have hone : level lt [a] 1 = [StrSym.term a] := by
        change DynStrings.round lt 1 [StrSym.term a] = _
        exact round_single lt 1 _
      intro A hA
      simp [grammar, hstay _ _ hone _ (kappa_pos _), StrSym.symsL, StrSym.syms] at hA
      simp [hA]
    | succ m =>
      have hl := level_one_pad lt a (n := m + 2) (by omega)
      intro A hA
      simp only [grammar, hstay _ _ hl _ (kappa_pos _)] at hA
      simpa [StrSym.symsL, StrSym.syms, Finset.pair_comm] using hA

private theorem unary_union (lt : ℕ → Order ℕ) {W : Multiset (List ℕ)}
    (hW : W ≠ 0) (hne : ∀ X ∈ W, X ≠ []) (hσ : sigmaColl W ≤ 1) :
    (∑ A ∈ W.toFinset.biUnion (fun Z => grammar lt Z), StrSym.weight A) ≤ 2 * W.card := by
  obtain ⟨X, hX⟩ := Multiset.exists_mem_of_ne_zero hW
  obtain ⟨a, _, rfl⟩ := List.exists_cons_of_ne_nil (hne X hX)
  have ha := singleton_coll hX (by simp : a ∈ a :: _)
  have hall (Y : List ℕ) (hY : Y ∈ W) : Y = List.replicate Y.length a := by
    apply List.eq_replicate_of_mem
    intro b hb
    have hb' := singleton_coll hY hb
    have h := Finset.card_le_one.mp hσ [b] hb' [a] ha
    simpa using h
  let F : Finset (StrSym ℕ) :=
    insert (.term a) (W.toFinset.image (fun Y => .run (.term a) Y.length))
  have hsubset : W.toFinset.biUnion (fun Z => grammar lt Z) ⊆ F := by
    intro A hA
    obtain ⟨Y, hY, hAY⟩ := Finset.mem_biUnion.mp hA
    have he := hall Y (Multiset.mem_toFinset.mp hY)
    have hm : A ∈ grammar lt (List.replicate Y.length a) := he ▸ hAY
    have hd := grammar_replicate lt a Y.length (List.length_pos_of_ne_nil (hne Y (Multiset.mem_toFinset.mp hY))) hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨Y, hY, rfl⟩)
  have hweight (A : StrSym ℕ) (hA : A ∈ F) : A.weight = 1 := by
    rcases Finset.mem_insert.mp hA with rfl | hA
    · rfl
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hA
      rfl
  have hcard : F.card ≤ W.card + 1 := calc
    _ ≤ (W.toFinset.image (fun Y => StrSym.run (.term a) Y.length)).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ _ := Nat.add_le_add_right (Finset.card_image_le.trans (Multiset.toFinset_card_le W)) 1
  have hpos := Multiset.card_pos.mpr hW
  calc
    _ ≤ ∑ A ∈ F, StrSym.weight A := Finset.sum_le_sum_of_subset hsubset
    _ = F.card := by rw [Finset.sum_congr rfl hweight]; simp
    _ ≤ _ := by omega

private theorem size_le_relative (lt : ℕ → Order ℕ) (S : List ℕ) :
    size lt S ≤ Grel lt S 0 := by
  classical
  unfold size Grel
  have hexcl : excl lt S 0 = grammar lt S := by simp [excl]
  rw [hexcl]
  exact Finset.sum_le_sum fun A _ => by cases A <;> simp [StrSym.weight, StrSym.deg]

/-- Collection grammar estimates by embedding the member parses in a padded text. -/
theorem solution :
    ∃ B : ℝ, 0 < B ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (ord : ℕ → Ω → StrSym ℕ → StrSym ℕ → Prop), IsRandomOrders μ ord →
        ∀ (W : Multiset (List ℕ)), (∀ Z ∈ W, Z ≠ []) →
          let g (ω : Ω) := ∑ A ∈ W.toFinset.biUnion (fun Z => grammar (fun k => ord k ω) Z),
            StrSym.weight A
          AEMeasurable (fun ω => (g ω : ENNReal)) μ ∧
            (∫⁻ ω, (g ω : ENNReal) ∂μ) ≤ ENNReal.ofReal (B * DColl W) ∧
            ∀ η : ℝ, 0 < η → η < 1 →
              μ {ω | ENNReal.ofReal (B * ((deltaColl W + (W.card : ℝ)) * tau (LColl W) η)) <
                (g ω : ENNReal)} ≤ ENNReal.ofReal η := by
  obtain ⟨E, hE, hExp⟩ := expected_size
  obtain ⟨R, hR, hRel⟩ := coarse_relative_bound
  let B := max 2 (max (32 * E) (30 * R))
  have hB₂ : 2 ≤ B := le_max_left _ _
  have hBE : 32 * E ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBR : 30 * R ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B, by linarith, ?_⟩
  intro Ω _ μ _ ord ho W hne g
  refine ⟨(union_weight_measurable ho W).aemeasurable, ?_⟩
  by_cases hW : W = 0
  · have hg (ω : Ω) : g ω = 0 := by simp [g, hW]
    constructor
    · simp [hg]
    · intro η _ _
      simp [hg]
  have hδ : 0 ≤ deltaColl W := maxRatio_nonneg _ _
  have hq : (1 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast Multiset.card_pos.mpr hW
  have hqD : (W.card : ℝ) ≤ DColl W := by
    rw [DColl, if_neg hW]
    have hqΔ : (W.card : ℝ) ≤ DeltaColl W := le_max_left _ _
    exact hqΔ.trans (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans hqΔ) (lg_lower _))
  by_cases hσ : 2 ≤ sigmaColl W
  · let F := W.toFinset.biUnion List.toFinset
    let a := F.sup id + 1
    let b := a + 1
    have hab : a ≠ b := by dsimp [b]; omega
    have hfresh (X : List ℕ) (hX : X ∈ W.toList) (c : ℕ) (hc : F.sup id < c) : c ∉ X := by
      intro h
      have hm : c ∈ F := Finset.mem_biUnion.mpr
        ⟨X, Multiset.mem_toFinset.mpr (Multiset.mem_toList.mp hX), List.mem_toFinset.mpr h⟩
      exact (not_lt_of_ge (Finset.le_sup (f := id) hm)) hc
    let T := padded a b W.toList
    obtain ⟨X, hX⟩ := Multiset.exists_mem_of_ne_zero hW
    have hXl := Multiset.mem_toList.mpr hX
    have hXlen := List.length_pos_of_ne_nil (hne X hX)
    have hTcontains : a ∈ T ∧ b ∈ T := by
      constructor
      · exact List.mem_flatMap.mpr ⟨X, hXl, by simp [padPiece, show 8 * X.length ≠ 0 by omega]⟩
      · exact List.mem_flatMap.mpr ⟨X, hXl, by simp [padPiece, show 8 * X.length ≠ 0 by omega]⟩
    have hσt : 2 ≤ sigma T := by
      have hs : ({[a], [b]} : Finset (List ℕ)) ⊆ subs 1 T := by
        intro Y hY
        simp only [Finset.mem_insert, Finset.mem_singleton] at hY
        rcases hY with rfl | rfl
        · exact singleton_subs hTcontains.1
        · exact singleton_subs hTcontains.2
      simpa [sigma, dsub, hab] using Finset.card_le_card hs
    have hT : T ≠ [] := fun h => by simpa [h] using hTcontains.1
    have hg (ω : Ω) : g ω ≤ size (fun k => ord k ω) T := by
      apply Finset.sum_le_sum_of_subset
      intro A hA
      obtain ⟨Y, hY, hAY⟩ := Finset.mem_biUnion.mp hA
      exact padded_grammar _ (ho.family ω) hab W.toList
        (fun Z hZ => hne Z (Multiset.mem_toList.mp hZ))
        (fun Z hZ => hfresh Z hZ a (by dsimp [a]; omega))
        (fun Z hZ => hfresh Z hZ b (by dsimp [b, a]; omega))
        (Multiset.mem_toList.mpr (Multiset.mem_toFinset.mp hY)) hAY
    constructor
    · have he (ω : Ω) : (g ω : ENNReal) ≤ (size (fun k => ord k ω) T : ENNReal) := by
        exact_mod_cast hg ω
      refine (lintegral_mono he).trans ((hExp Ω μ ord ho T hσt).trans ?_)
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ E * (32 * DColl W) := mul_le_mul_of_nonneg_left (padded_Dspace hW hne hσ hσt) hE.le
        _ = (32 * E) * DColl W := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hBE ((by positivity : 0 ≤ (W.card : ℝ)).trans hqD)
    · intro η hη hη₁
      have htau : tau T.length η ≤ 6 * tau (LColl W) η := by
        apply tau_at_scaled_length (by positivity) ?_ hη hη₁
        change ((padded a b W.toList).length : ℝ) ≤ 17 * (LColl W : ℝ)
        exact_mod_cast (padded_lengths a b W hne).2
      have hτ₀ : 0 ≤ tau (LColl W) η :=
        ((by norm_num : (0 : ℝ) ≤ 1).trans (lg_lower _)).trans (tau_lower _ hη hη₁)
      have hγ : 1 + deltaRel T 0 ≤ 5 * (deltaColl W + (W.card : ℝ)) := by
        rw [deltaRel_zero]
        have hd := padded_delta a b hW
        change delta T ≤ _ at hd
        have hmax : DeltaColl W ≤ deltaColl W + (W.card : ℝ) :=
          max_le (by linarith) (by linarith)
        linarith only [hd, hmax, hq, hδ]
      have hτT₀ : 0 ≤ tau T.length η :=
        ((by norm_num : (0 : ℝ) ≤ 1).trans (lg_lower _)).trans (tau_lower _ hη hη₁)
      have htotal : R * ((1 + deltaRel T 0) * tau T.length η) ≤
          B * ((deltaColl W + (W.card : ℝ)) * tau (LColl W) η) := calc
        _ ≤ R * ((5 * (deltaColl W + (W.card : ℝ))) * (6 * tau (LColl W) η)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul hγ htau hτT₀ (by positivity)) hR.le
        _ = (30 * R) * ((deltaColl W + (W.card : ℝ)) * tau (LColl W) η) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hBR (by positivity)
      refine (measure_mono ?_).trans (hRel T 0 Ω μ ord hT ho η hη hη₁)
      intro ω hω
      have hv := (hg ω).trans (size_le_relative (fun k => ord k ω) T)
      exact ((ENNReal.ofReal_le_ofReal htotal).trans_lt hω).trans_le (by exact_mod_cast hv)
  · have hg (ω : Ω) : g ω ≤ 2 * W.card := unary_union _ hW hne (by omega)
    have hg' (ω : Ω) : (g ω : ENNReal) ≤ ENNReal.ofReal (2 * (W.card : ℝ)) := by
      rw [show (2 : ℝ) * ↑W.card = ((2 * W.card : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
      exact_mod_cast hg ω
    constructor
    · refine (lintegral_mono hg').trans ?_
      rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul hB₂ hqD (by positivity) (hB₂.trans' (by norm_num)))
    · intro η hη hη₁
      have ht : 1 ≤ tau (LColl W) η := (lg_lower _).trans (tau_lower _ hη hη₁)
      have hc : (W.card : ℝ) ≤ (deltaColl W + (W.card : ℝ)) * tau (LColl W) η :=
        (le_add_of_nonneg_left hδ).trans (le_mul_of_one_le_right (by positivity) ht)
      have hcoeff : 2 * (W.card : ℝ) ≤ B * ((deltaColl W + (W.card : ℝ)) * tau (LColl W) η) :=
        mul_le_mul hB₂ hc (by positivity) (by linarith)
      have hempty : {ω | ENNReal.ofReal (B * ((deltaColl W + (W.card : ℝ)) * tau (LColl W) η)) <
          (g ω : ENNReal)} = ∅ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        exact not_lt_of_ge ((hg' ω).trans (ENNReal.ofReal_le_ofReal hcoeff))
      rw [hempty, measure_empty]
      exact zero_le
