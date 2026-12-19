-- Prove2me | solution 1 for RobustTechReg.corollary_1
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:39:12.964248+00:00
-- url     : https://prove2.me/submissions/b3ef5614-0eba-44ed-9324-2a78b9bac839

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open RobustTechReg

noncomputable section

universe u
variable {Ω : Type u} [MeasurableSpace Ω]

private def coin : Measure Bool :=
  ENNReal.ofReal (1/2) • Measure.dirac false + ENNReal.ofReal (1/2) • Measure.dirac true

private instance : IsProbabilityMeasure coin := by
  constructor
  simp only [coin, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2)]
  norm_num

private def state (b : Bool) : ℝ := if b then 1 else 0

open Set
open scoped Pointwise

private lemma selector : ∃ T : Set ℝ, T ⊆ Icc (1/2) 1 ∧ volume T ≠ 0 ∧
    ∀ A ⊆ T, MeasurableSet A → volume A = 0 := by
  classical
  let I : Set ℝ := Icc (1/2) 1
  let C := fun x : ℝ => {y ∈ I | ∃ q : ℚ, y = x + q}
  have refl (x : ℝ) (h : x ∈ I) : x ∈ C x := ⟨h, 0, by simp⟩
  have same (x y : ℝ) (q : ℚ) (h : y = x + q) : C x = C y := by
    ext z
    constructor
    · rintro ⟨hz, t, rfl⟩
      exact ⟨hz, t-q, by push_cast; linarith⟩
    · rintro ⟨hz, t, rfl⟩
      exact ⟨hz, q+t, by push_cast; linarith⟩
  let r := fun A : Set ℝ => if h : A.Nonempty then h.choose else 0
  have hr (x : ℝ) (hx : x ∈ I) : r (C x) ∈ C x := by
    have h : (C x).Nonempty := ⟨x, refl x hx⟩
    rw [show r (C x) = h.choose from dif_pos h]
    exact h.choose_spec
  let T := {x ∈ I | r (C x) = x}
  refine ⟨T, fun _ h => h.1, ?_, ?_⟩
  · intro hz
    have hcover : I ⊆ ⋃ q : ℚ, (fun x : ℝ => x + (q : ℝ)) ⁻¹' T := by
      intro x hx
      obtain ⟨hrI, q, hq⟩ := hr x hx
      refine mem_iUnion.mpr ⟨q, ?_⟩
      change x + (q : ℝ) ∈ T
      rw [← hq]
      exact ⟨hrI, by rw [← same _ _ q hq]⟩
    have h0 : volume I = 0 := measure_mono_null hcover (measure_iUnion_null fun q => by
      rw [measure_preimage_add_right, hz])
    norm_num [I, Real.volume_Icc] at h0
  · intro A hsub hm
    by_contra hpos
    have hn : A - A ∈ 𝓝 (0 : ℝ) :=
      Measure.sub_mem_nhds_zero_of_addHaar_pos volume A hm (pos_of_ne_zero hpos)
    obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hn
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hε
    have hmem : (q : ℝ) ∈ A - A := he (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hq]; exact hq')
    obtain ⟨x, hx, y, hy, heq⟩ := hmem
    have hc := same y x q (by linarith)
    have e : x = y := (hsub hx).2.symm.trans ((congrArg r hc.symm).trans (hsub hy).2)
    linarith

private lemma outerLaw {X : Type} [MeasurableSpace X] (D : Set X) (μ : Measure X)
    (hnull : ∀ B : Set X, MeasurableSet B → Disjoint B D → μ B = 0) :
    ∃ P : Measure (↥D), P.map Subtype.val = μ := by
  classical
  have ext (A : Set (↥D)) (hA : MeasurableSet A) :
      ∃ B : Set X, MeasurableSet B ∧ Subtype.val ⁻¹' B = A := hA
  choose rep hrep herep using ext
  let m : ∀ A : Set (↥D), MeasurableSet A → ℝ≥0∞ := fun A h => μ (rep A h)
  have zero : m ∅ MeasurableSet.empty = 0 := by
    apply hnull _ (hrep _ _)
    rw [Set.disjoint_left]
    intro x hx hd
    have hmem : (⟨x,hd⟩ : ↥D) ∈ Subtype.val ⁻¹' rep ∅ MeasurableSet.empty := hx
    rw [herep] at hmem
    exact hmem
  have same {A B : Set X} (ha : MeasurableSet A) (hb : MeasurableSet B)
      (he : (Subtype.val : ↥D → X) ⁻¹' A = Subtype.val ⁻¹' B) : μ A = μ B := by
    apply measure_congr
    have hn : μ ((A \ B) ∪ (B \ A)) = 0 := by
      apply hnull _ ((ha.diff hb).union (hb.diff ha))
      rw [Set.disjoint_left]
      intro x hx hd
      have hiff := Set.ext_iff.mp he ⟨x,hd⟩
      change x ∈ A ↔ x ∈ B at hiff
      exact hx.elim (fun h => h.2 (hiff.mp h.1)) (fun h => h.2 (hiff.mpr h.1))
    have hz : ∀ᵐ x ∂μ, x ∉ (A \ B) ∪ (B \ A) := by
      rw [ae_iff]
      simpa only [not_not, setOf_mem_eq] using hn
    filter_upwards [hz] with x hx
    exact propext ⟨fun ha => Classical.byContradiction fun hb => hx (Or.inl ⟨ha,hb⟩),
      fun hb => Classical.byContradiction fun ha => hx (Or.inr ⟨hb,ha⟩)⟩
  have union : ∀ ⦃f : ℕ → Set (↥D)⦄ (h : ∀ i, MeasurableSet (f i)),
      Pairwise (fun i j => Disjoint (f i) (f j)) →
      m (⋃ i, f i) (MeasurableSet.iUnion h) = ∑' i, m (f i) (h i) := by
    intro f h hd
    let B := fun i => rep (f i) (h i)
    have hm (i) : MeasurableSet (B i) := hrep _ _
    have hdis : Pairwise (fun i j => AEDisjoint μ (B i) (B j)) := by
      intro i j hij
      apply hnull _ ((hm i).inter (hm j))
      rw [Set.disjoint_left]
      intro x hx hxD
      have hi : (⟨x,hxD⟩ : ↥D) ∈ Subtype.val ⁻¹' rep (f i) (h i) := hx.1
      have hj : (⟨x,hxD⟩ : ↥D) ∈ Subtype.val ⁻¹' rep (f j) (h j) := hx.2
      rw [herep] at hi hj
      exact Set.disjoint_left.mp (hd hij) hi hj
    refine Eq.trans ?_ (measure_iUnion₀ (f := B) hdis (fun i => (hm i).nullMeasurableSet))
    apply same (hrep _ _) (MeasurableSet.iUnion hm)
    simp [herep, Set.preimage_iUnion, B]
  refine ⟨Measure.ofMeasurable m zero union, ?_⟩
  ext B hB
  rw [Measure.map_apply measurable_subtype_coe hB,
    Measure.ofMeasurable_apply _ (measurable_subtype_coe hB)]
  exact same (hrep _ _) hB (herep _ _)

private def graph (T : Set ℝ) : Set (Bool × ℝ) := {p | p.1 = true ↔ p.2 ∈ T}

private lemma makeLaw : ∃ (T : Set ℝ) (_ : T ⊆ Icc (1/2) 1) (μ : Measure ℝ)
    (_ : IsProbabilityMeasure μ) (Q : Measure (↥(graph T))),
    IsProbabilityMeasure Q ∧ Q.map Subtype.val = coin.prod μ := by
  obtain ⟨T, hT, ht, hs⟩ := selector
  have hf : volume T ≠ ∞ := ne_of_lt (lt_of_le_of_lt (measure_mono hT)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
  let μ := (volume T)⁻¹ • (volume : Measure ℝ).restrict T
  have hμ : IsProbabilityMeasure μ := by
    constructor
    unfold μ
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel ht hf]
  have hnull (B : Set (Bool × ℝ)) (hm : MeasurableSet B) (hd : Disjoint B (graph T)) :
      (coin.prod μ) B = 0 := by
    have h (b : Bool) : μ (Prod.mk b ⁻¹' B) = 0 := by
      have ha : MeasurableSet (Prod.mk b ⁻¹' B) := (measurable_const.prodMk measurable_id) hm
      have hz : volume ((Prod.mk b ⁻¹' B) ∩ T) = 0 := by
        cases b
        · have hsub : (Prod.mk false ⁻¹' B) ⊆ T := by
            intro x hx
            by_contra he
            exact Set.disjoint_left.mp hd (show (false,x) ∈ B from hx) (by simp [graph, he])
          rw [inter_eq_self_of_subset_left hsub]
          exact hs _ hsub ha
        · have he : (Prod.mk true ⁻¹' B) ∩ T = ∅ := by
            apply eq_empty_of_forall_notMem
            intro x hx
            exact Set.disjoint_left.mp hd (show (true,x) ∈ B from hx.1) (by simp [graph, hx.2])
          rw [he, measure_empty]
      simp only [μ, Measure.smul_apply, Measure.restrict_apply ha, hz, smul_eq_mul, mul_zero]
    rw [Measure.prod_apply hm]
    simp [h]
  obtain ⟨Q, hQ⟩ := outerLaw (graph T) (coin.prod μ) hnull
  refine ⟨T,hT,μ,hμ,Q,⟨?_⟩,hQ⟩
  have e := congrArg (fun ν : Measure (Bool × ℝ) => ν Set.univ) hQ
  simpa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ] using e

private def levels : TechSpace where
  carrier := Set.Icc 0 1
  isCompact := isCompact_Icc
  nonempty := ⟨0, by simp⟩
  nonneg := Set.Icc_subset_Ici_self
  discrete_or_continuous := Or.inr ⟨0, 1, zero_le_one, rfl⟩

private def low : levels.Lvl := ⟨0, by simp [levels]⟩

private def value : StatePayoff := ⟨id, fun x => -2*x⟩

private lemma principal : IsPrincipalPayoff value := by
  refine ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => mul_lt_mul_of_neg_left h (by norm_num),
    contDiff_id.contDiffOn, (contDiff_const.mul contDiff_id).contDiffOn,
    rfl, by simp [value]⟩

private def draw {T : Set ℝ} (p : (↥(graph T)) × Ω) : Bool × ℝ := p.1.val
private def sig {T : Set ℝ} (p : (↥(graph T)) × Ω) : Fin 1 → ℝ := fun _ => (draw p).2

private lemma drawMeas {T : Set ℝ} : Measurable (draw (Ω := Ω) (T := T)) :=
  measurable_subtype_coe.comp measurable_fst

private lemma sigMeas {T : Set ℝ} : Measurable (sig (Ω := Ω) (T := T)) :=
  measurable_pi_iff.mpr fun _ => measurable_snd.comp drawMeas

private def economy {T : Set ℝ} (R : Measure ((↥(graph T)) × Ω)) [IsProbabilityMeasure R] :
    Model ((↥(graph T)) × Ω) where
  P := R
  isProb := inferInstance
  θ := fun p => state (draw p).1
  θ_meas := (measurable_of_finite state).comp (measurable_fst.comp drawMeas)
  θ_binary := by intro p; simp only [state]; split <;> simp
  v := value
  hv := principal

private def obs (T : Set ℝ) (Ω : Type u) [MeasurableSpace Ω] :
    Filtration levels.Lvl (inferInstance : MeasurableSpace ((↥(graph T)) × Ω)) :=
  MeasureTheory.Filtration.const _ (MeasurableSpace.comap sig inferInstance) sigMeas.comap_le

private lemma obsTop (T : Set ℝ) :
    RobustTechReg.Filtration.top' (obs T Ω) = MeasurableSpace.comap sig inferInstance := by
  change (⨆ _ : levels.Lvl, MeasurableSpace.comap sig inferInstance) = _
  simp

section law
variable {T : Set ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {R : Measure ((↥(graph T)) × Ω)} [IsProbabilityMeasure R]

private lemma independence (hR : R.map draw = coin.prod μ) :
    IndepFun (economy R).θ sig R := by
  have hi : IndepFun (fun p : Bool × ℝ => state p.1) (fun p => fun _ : Fin 1 => p.2) (coin.prod μ) :=
    indepFun_prod (measurable_of_finite state) (measurable_pi_iff.mpr fun _ => measurable_id)
  rw [← hR] at hi
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B ha hb
  have h1 : Measurable (fun p : Bool × ℝ => state p.1) := (measurable_of_finite state).comp measurable_fst
  have h2 : Measurable (fun p : Bool × ℝ => fun _ : Fin 1 => p.2) :=
    measurable_pi_iff.mpr fun _ => measurable_snd
  have he := hi.measure_inter_preimage_eq_mul A B ha hb
  rw [Measure.map_apply drawMeas ((h1 ha).inter (h2 hb)), Measure.map_apply drawMeas (h1 ha),
    Measure.map_apply drawMeas (h2 hb)] at he
  exact he

private lemma statePos (hR : R.map draw = coin.prod μ) (b : Bool) :
    R ((economy R).θ ⁻¹' {state b}) ≠ 0 := by
  have e : (economy R).θ ⁻¹' {state b} = draw ⁻¹' (({b} : Set Bool) ×ˢ (Set.univ : Set ℝ)) := by
    ext p
    change state (draw p).1 = state b ↔ (draw p).1 = b ∧ (draw p).2 ∈ Set.univ
    cases b <;> cases (draw p).1 <;> simp [state]
  rw [e, ← Measure.map_apply drawMeas ((measurableSet_singleton _).prod MeasurableSet.univ),
    hR, Measure.prod_prod, measure_univ, mul_one]
  cases b <;> norm_num [coin, Measure.dirac_apply]

private lemma stateTrim (hR : R.map draw = coin.prod μ) :
    ((economy R).stateLaw 0).trim (RobustTechReg.Filtration.top'_le (obs T Ω)) =
    ((economy R).stateLaw 1).trim (RobustTechReg.Filtration.top'_le (obs T Ω)) := by
  refine @Measure.ext _ (RobustTechReg.Filtration.top' (obs T Ω)) _ _ ?_
  intro s hs
  rw [trim_measurableSet_eq _ hs, trim_measurableSet_eq _ hs]
  rw [obsTop] at hs
  have key (b : Bool) : (economy R).stateLaw (state b) s = R s := by
    obtain ⟨t, ht, rfl⟩ := hs
    have hi := (independence hR).measure_inter_preimage_eq_mul {state b} t (measurableSet_singleton _) ht
    change (R[|(economy R).θ ⁻¹' {state b}]) _ = _
    rw [cond_apply ((economy R).θ_meas (measurableSet_singleton _)), hi,
      ← mul_assoc, ENNReal.inv_mul_cancel (statePos hR b) (measure_ne_top _ _), one_mul]
  exact (key false).trans (key true).symm

private lemma prior (hR : R.map draw = coin.prod μ) : (economy R).prior = 1/2 := by
  have hm : Measurable (fun p : Bool × ℝ => state p.1) := (measurable_of_finite state).comp measurable_fst
  change (∫ p, state (draw p).1 ∂ R) = _
  rw [← integral_map drawMeas.aemeasurable hm.aestronglyMeasurable, hR, integral_fun_fst state]
  simp only [probReal_univ, one_smul]
  rw [coin, integral_add_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  · rw [ENNReal.toReal_ofReal (by norm_num)]
    norm_num [state]
  all_goals exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top

end law

private def market {T : Set ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (P : Measure Ω) [IsProbabilityMeasure P] (ξ : Ω → ℝ)
    (hξ : Measurable ξ) (hlaw : P.map ξ = volume.restrict (Icc 0 1))
    (Q : Measure (↥(graph T))) [IsProbabilityMeasure Q] (hR : (Q.prod P).map draw = coin.prod μ) :
    Setting (economy (Q.prod P)) levels where
  G := obs T Ω
  G_rc := by
    intro l
    refine iInf_le_of_le (1 : ℝ) (iInf_le_of_le zero_lt_one ?_)
    exact iSup_le fun _ => iSup_le fun _ => le_rfl
  signal := by
    refine ⟨1, fun _ => sig, fun _ => sigMeas, fun _ _ => continuousWithinAt_const, ?_⟩
    intro l
    exact le_antisymm (le_iSup₂_of_le l le_rfl le_rfl) (iSup₂_le fun _ _ => le_rfl)
  absCont := by
    intro _ _
    rw [stateTrim hR]
    exact ⟨Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩
  adverse := fun _ _ hn => (hn (stateTrim hR).symm).elim
  rich := by
    refine ⟨ξ ∘ Prod.snd, hξ.comp measurable_snd, ?_, ?_⟩
    · change (Q.prod P).map (ξ ∘ Prod.snd) = _
      rw [← Measure.map_map hξ measurable_snd, Measure.map_snd_prod, measure_univ, one_smul, hlaw]
    · rw [obsTop]
      have h : Indep (MeasurableSpace.comap (ξ ∘ Prod.snd) inferInstance)
          (MeasurableSpace.comap Prod.fst inferInstance) (Q.prod P) :=
        (indepFun_prod (measurable_id (α := ↥(graph T))) hξ).symm
      refine indep_of_indep_of_le_right h (sup_le ?_ ?_)
      · intro t ht
        obtain ⟨s, hs, rfl⟩ := ht
        exact ⟨(fun q : ↥(graph T) => state q.val.1) ⁻¹' s,
          ((measurable_of_finite state).comp (measurable_fst.comp measurable_subtype_coe)) hs, rfl⟩
      · intro t ht
        obtain ⟨s, hs, rfl⟩ := ht
        have hm : Measurable (fun q : ↥(graph T) => fun _ : Fin 1 => q.val.2) :=
          measurable_pi_iff.mpr fun _ => measurable_snd.comp measurable_subtype_coe
        exact ⟨_, hm hs, rfl⟩

private lemma sigma_le {L : TechSpace} (F : Filtration L.Lvl ‹MeasurableSpace Ω›)
    (l : Ω → L.Lvl) : stopSigma F l ≤ ‹MeasurableSpace Ω› :=
  MeasurableSpace.generateFrom_le fun _ h => (iSup_le F.le) _ h.1

private def informed {L : TechSpace} {M : Model Ω} (S : Setting M L) : Learning S where
  F := MeasureTheory.Filtration.const _ _ le_rfl
  rc := by
    intro l
    refine iInf_le_of_le (1 : ℝ) (iInf_le_of_le zero_lt_one ?_)
    exact iSup_le fun _ => iSup_le fun _ => le_rfl
  finer := S.G.le

private lemma fullStop {L : TechSpace} {M : Model Ω} (S : Setting M L)
    (l : Ω → L.Lvl) (hl : ∀ x, MeasurableSet {ω | l ω ≤ x}) :
    IsStopLevel (informed S).F l := by
  intro x
  change MeasurableSet {ω | (↑(l ω) : WithTop L.Lvl) ≤ ↑x}
  simpa using hl x

private lemma fullBelief {L : TechSpace} {M : Model Ω} (S : Setting M L)
    (l : Ω → L.Lvl) (hl : ∀ x, MeasurableSet {ω | l ω ≤ x}) :
    belief M (informed S).F l = M.θ := by
  have : IsProbabilityMeasure M.P := M.isProb
  have e : stopSigma (informed S).F l = ‹MeasurableSpace Ω› := by
    refine le_antisymm (sigma_le _ _) ?_
    intro t ht
    apply MeasurableSpace.measurableSet_generateFrom
    exact ⟨(le_iSup (informed S).F L.bot) t ht, fun x => ht.inter (hl x)⟩
  have hi : Integrable M.θ M.P := by
    refine (integrable_const (1 : ℝ)).mono' M.θ_meas.aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω => by rcases M.θ_binary ω with h|h <;> simp [h]
  rw [belief, e]
  exact condExp_of_stronglyMeasurable le_rfl M.θ_meas.stronglyMeasurable hi

private lemma expectation {P : Measure Ω} {f : Ω → ℝ} (hf : Integrable f P) :
    eExp P (fun ω => (f ω : EReal)) = ((∫ ω, f ω ∂P : ℝ) : EReal) := by
  have hn : ∫⁻ ω, ENNReal.ofReal (-f ω) ∂P ≠ ∞ := hf.neg.lintegral_lt_top.ne
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, EReal.coe_sub,
    EReal.coe_ennreal_toReal hf.lintegral_lt_top.ne, EReal.coe_ennreal_toReal hn]
  simp [eExp, ← EReal.coe_neg, hn]

private lemma expectation_mono {P : Measure Ω} {X Y : Ω → EReal} (h : ∀ ω, X ω ≤ Y ω) :
    eExp P X ≤ eExp P Y := by
  have hpos : (∫⁻ ω, (X ω).toENNReal ∂P) ≤ ∫⁻ ω, (Y ω).toENNReal ∂P :=
    lintegral_mono fun ω => EReal.toENNReal_le_toENNReal (h ω)
  have hneg : (∫⁻ ω, (-Y ω).toENNReal ∂P) ≤ ∫⁻ ω, (-X ω).toENNReal ∂P :=
    lintegral_mono fun ω => EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (h ω))
  unfold eExp
  split
  · exact bot_le
  · rename_i hx
    rw [if_neg (fun he => hx (top_unique (he.ge.trans hneg)))]
    exact add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hpos)
      (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hneg))

private lemma binaryInt (M : Model Ω) : Integrable M.θ M.P := by
  have : IsProbabilityMeasure M.P := M.isProb
  refine (integrable_const (1 : ℝ)).mono' M.θ_meas.aestronglyMeasurable ?_
  exact Eventually.of_forall fun ω => by rcases M.θ_binary ω with h|h <;> simp [h]

private lemma stopMeas {F : Filtration levels.Lvl ‹MeasurableSpace Ω›}
    (l : Ω → levels.Lvl) (hl : IsStopLevel F l) :
    Measurable[stopSigma F l] (fun ω => (l ω : ℝ)) := by
  apply measurable_of_Iic
  intro t
  by_cases hn : t < 0
  · have he : (fun ω => (l ω : ℝ)) ⁻¹' Set.Iic t = ∅ := by
      ext ω
      exact iff_false_intro (not_le.mpr (hn.trans_le (l ω).property.1))
    rw [he]; simp
  by_cases ht : 1 < t
  · have he : (fun ω => (l ω : ℝ)) ⁻¹' Set.Iic t = Set.univ := by
      ext ω
      exact iff_true_intro ((l ω).property.2.trans ht.le)
    rw [he]; exact MeasurableSet.univ
  let x : levels.Lvl := ⟨t, le_of_not_gt hn, le_of_not_gt ht⟩
  have h (y : levels.Lvl) : MeasurableSet[F y] {ω | l ω ≤ y} := by
    simpa using IsStoppingTime.measurableSet_le hl y
  change MeasurableSet[stopSigma F l] {ω | l ω ≤ x}
  apply MeasurableSpace.measurableSet_generateFrom
  refine ⟨(le_iSup F x) _ (h x), fun y => ?_⟩
  have he : {ω | l ω ≤ x} ∩ {ω | l ω ≤ y} = {ω | l ω ≤ min x y} := by ext; simp
  rw [he]
  exact F.mono (min_le_right _ _) _ (h _)

private def realized (M : Model Ω) (l : Ω → levels.Lvl) (ω : Ω) : ℝ :=
  3 * ((l ω : ℝ) * M.θ ω) - 2 * (l ω : ℝ)

private lemma realize (M : Model Ω) (F : Filtration levels.Lvl ‹MeasurableSpace Ω›)
    (l : Ω → levels.Lvl) (hl : IsStopLevel F l) :
    Integrable (indRV M F value l) M.P ∧ Integrable (realized M l) M.P ∧
    payVal M F value l = ∫ ω, realized M l ω ∂M.P := by
  have : IsProbabilityMeasure M.P := M.isProb
  let x := fun ω => (l ω : ℝ)
  have hm : Measurable[stopSigma F l] x := stopMeas l hl
  have ha : AEStronglyMeasurable x M.P := (hm.mono (sigma_le F l) le_rfl).aestronglyMeasurable
  have hb : ∀ᵐ ω ∂M.P, ‖x ω‖ ≤ 1 := by
    refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ x ω from (l ω).property.1)]
    exact (l ω).property.2
  have hx : Integrable x M.P := (integrable_const (1 : ℝ)).mono' ha hb
  have ht : Integrable (x * M.θ) M.P := (binaryInt M).bdd_mul ha hb
  have hμ : Integrable (belief M F l) M.P := integrable_condExp
  have hy : Integrable (x * belief M F l) M.P := hμ.bdd_mul ha hb
  have he : indRV M F value l = fun ω => 3 * (x * belief M F l) ω - 2 * x ω := by
    funext ω
    simp only [indRV, StatePayoff.ind, value, id_eq, x, Pi.mul_apply]
    ring
  have hi : (∫ ω, (x * belief M F l) ω ∂M.P) = ∫ ω, (x * M.θ) ω ∂M.P := by
    rw [← integral_condExp (f := x * M.θ) (sigma_le F l)]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hm.stronglyMeasurable ht (binaryInt M)).symm
  refine ⟨he.symm ▸ ((hy.const_mul 3).sub (hx.const_mul 2)),
    (ht.const_mul 3).sub (hx.const_mul 2), ?_⟩
  change (∫ ω, indRV M F value l ω ∂M.P) = ∫ ω, 3 * (x * M.θ) ω - 2 * x ω ∂M.P
  rw [he, integral_sub (hy.const_mul _) (hx.const_mul _), integral_sub (ht.const_mul _) (hx.const_mul _),
    integral_const_mul, integral_const_mul 3, hi]

section gate
variable {T : Set ℝ} (hT : T ⊆ Icc (1/2) 1)

private def prize (p : (↥(graph T)) × Ω) : levels.Lvl :=
  ⟨if (draw p).1 then (draw p).2 else 0, by
    split
    · rename_i hb
      have h := hT (p.1.property.mp hb)
      exact ⟨(show (0 : ℝ) ≤ 1/2 by norm_num).trans h.1, h.2⟩
    · simp [levels]⟩

private lemma prizeMeas : Measurable (fun p : (↥(graph T)) × Ω => (prize hT p : ℝ)) :=
  Measurable.ite (measurableSet_eq_fun (measurable_fst.comp drawMeas) measurable_const)
    (measurable_snd.comp drawMeas) measurable_const

private def gate (x : levels.Lvl) (p : (↥(graph T)) × Ω) : EReal :=
  if x = low ∨ x = prize hT p then 0 else ⊤

private lemma gateCases (x : levels.Lvl) (p : (↥(graph T)) × Ω) (hx : x ≠ low) :
    x = prize hT p ↔ (x : ℝ) = (draw p).2 ∧ (x : ℝ) ∈ T := by
  constructor
  · intro he
    have h : (draw p).1 = true := by
      by_contra h
      exact hx (he.trans (Subtype.ext (by simp [prize, h, low])))
    have e : (x : ℝ) = (draw p).2 := by rw [he]; simp [prize, h]
    exact ⟨e, e.symm ▸ (show (draw p).2 ∈ T from p.1.property.mp h)⟩
  · rintro ⟨he, hm⟩
    have h : (draw p).1 = true := p.1.property.mpr (he ▸ hm)
    exact Subtype.ext (by simp [prize, h, he])

private lemma gateValid {R : Measure ((↥(graph T)) × Ω)} [IsProbabilityMeasure R]
    (S : Setting (economy R) levels) (hG : S.G = obs T Ω) : InPhi S (gate hT) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [hG]
    apply Measurable.ite _ measurable_const measurable_const
    by_cases hx : x = low
    · simp [hx]
    have hm : Measurable[(obs T Ω) x] (sig (T := T) (Ω := Ω)) := Measurable.of_comap_le le_rfl
    have ht : Measurable[(obs T Ω) x] (fun p => (draw p).2) := (measurable_pi_apply 0).comp hm
    simp only [hx, false_or, gateCases hT _ _ hx]
    by_cases he : (x : ℝ) ∈ T
    · simp only [he, and_true]
      exact measurableSet_eq_fun measurable_const ht
    · simp [he]
  · intro p x a ha
    change a < gate hT x p at ha
    by_cases hx : x = low ∨ x = prize hT p
    · rw [gate, if_pos hx] at ha
      refine Eventually.of_forall fun y => ?_
      change a < gate hT y p
      unfold gate
      split
      · exact ha
      · exact ha.trans (by simp)
    · have hm : ({low, prize hT p} : Set levels.Lvl)ᶜ ∈ 𝓝 x :=
        ((Set.finite_singleton _).insert _).isClosed.isOpen_compl.mem_nhds (by simpa using hx)
      rw [gate, if_neg hx] at ha
      filter_upwards [hm] with y hy
      rw [gate, if_neg (by simpa using hy)]
      exact ha
  · have hz (x : levels.Lvl) (p : (↥(graph T)) × Ω) : (gate hT x p).toReal = 0 := by
      unfold gate; split <;> simp
    simp only [hz]
    exact uniformIntegrable_const le_rfl ENNReal.one_ne_top (memLp_const (μ := R) _)

end gate

private lemma publicPay {M : Model Ω} (hv : M.v = value) (hp : M.prior = 1/2)
    (S : Setting M levels) (hs : ∀ x, S.G x = S.G low)
    (hind : Indep (MeasurableSpace.comap M.θ inferInstance) (S.G low) M.P)
    (l : Ω → levels.Lvl) (hl : IsStopLevel S.G l) :
    payVal M S.G M.v l ≤ 0 ∧ (0 ≤ payVal M S.G M.v l → ∀ᵐ ω ∂M.P, l ω ≤ low) := by
  have : IsProbabilityMeasure M.P := M.isProb
  have he : stopSigma S.G l = S.G low := by
    apply le_antisymm
    · apply MeasurableSpace.generateFrom_le
      exact fun _ h => (iSup_le fun x => (hs x).le) _ h.1
    · intro A h
      apply MeasurableSpace.measurableSet_generateFrom
      refine ⟨(le_iSup S.G low) _ h, fun x => ?_⟩
      apply MeasurableSet.inter ((hs x).ge _ h)
      simpa using IsStoppingTime.measurableSet_le hl x
  have hm : Measurable[MeasurableSpace.comap M.θ inferInstance] M.θ := Measurable.of_comap_le le_rfl
  have hμ : belief M S.G l =ᵐ[M.P] fun _ => (1/2 : ℝ) := by
    rw [belief, he, ← hp]
    exact condExp_indep_eq M.θ_meas.comap_le (S.G.le low) hm.stronglyMeasurable hind
  let Z := indRV M S.G value l
  have hn : Z ≤ᵐ[M.P] 0 := by
    filter_upwards [hμ] with ω hw
    simp only [Z, indRV, StatePayoff.ind, value, id_eq, hw, Pi.zero_apply]
    linarith [show (0 : ℝ) ≤ l ω from (l ω).property.1]
  rw [hv]
  have hle := integral_nonpos_of_ae hn
  refine ⟨hle, fun h => ?_⟩
  have hn' : 0 ≤ᵐ[M.P] -Z := hn.mono fun _ h => neg_nonneg.mpr h
  have hz : ∫ ω, (-Z) ω ∂M.P = 0 := by
    simp only [Pi.neg_apply, integral_neg]
    exact neg_eq_zero.mpr (le_antisymm hle h)
  have ha := (integral_eq_zero_iff_of_nonneg_ae hn' (realize M S.G l hl).1.neg).mp hz
  filter_upwards [ha, hμ] with ω hw hω
  change (l ω : ℝ) ≤ 0
  simp only [Pi.neg_apply, Z, indRV, StatePayoff.ind, value, id_eq, hω, Pi.zero_apply] at hw
  linarith

private lemma baseOptimal {M : Model Ω} (hv : M.v = value) (hp : M.prior = 1/2)
    (S : Setting M levels) (hs : ∀ x, S.G x = S.G low)
    (hind : Indep (MeasurableSpace.comap M.θ inferInstance) (S.G low) M.P) :
    IsLBar S (fun _ => low) := by
  have hz : payVal M S.G M.v (fun _ => low) = 0 := by
    simp [payVal, hv, value, StatePayoff.ind, low]
  have hb : IsPrincipalOpt S (fun _ => low) :=
    ⟨isStoppingTime_const _ _, fun l hl => (publicPay hv hp S hs hind l hl).1.trans_eq hz.symm⟩
  exact ⟨hb, fun l hl => (publicPay hv hp S hs hind l hl.1).2 (hz.ge.trans (hl.2 _ hb.1))⟩

private lemma boundD {M : Model Ω} (hv : M.v = value) (S : Setting M levels)
    (hb : IsLBar S (fun _ => low)) (φ : levels.Lvl → Ω → EReal) : worstD S φ ≤ 0 := by
  let F : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hu : M.v ∈ AgentPrefs M.v := ⟨id, strictMono_id, convexOn_id convex_univ, rfl⟩
  refine iInf_le_of_le F (iInf₂_le_of_le M.v hu ?_)
  have h : outcome S F M.v φ ≤ 0 := by
    unfold outcome
    split
    · rename_i he
      rw [lstar, dif_pos he]
      refine (hb.1.2 _ he.choose_spec.1.1).trans ?_
      simp [payVal, hv, value, StatePayoff.ind, low]
    · exact le_rfl
  exact_mod_cast h

section gateOptimal
variable {T : Set ℝ} (hT : T ⊆ Icc (1/2) 1) {R : Measure ((↥(graph T)) × Ω)} [IsProbabilityMeasure R]

private lemma supported (S : Setting (economy R) levels) (F : Learning S) (u : StatePayoff)
    (l : (↥(graph T)) × Ω → levels.Lvl) (hl : IsOpt S F u (gate hT) l) :
    ∀ᵐ p ∂ R, l p = low ∨ l p = prize hT p := by
  let A := {p | (l p : ℝ) = 0 ∨ (l p : ℝ) = (prize hT p : ℝ)}
  have hm : Measurable (fun p => (l p : ℝ)) := (stopMeas l hl.1).mono (sigma_le F.F l) le_rfl
  have hA : MeasurableSet A := (measurableSet_eq_fun hm measurable_const).union
    (measurableSet_eq_fun hm (prizeMeas hT))
  have hB : MeasurableSet {p | ¬ (l p = low ∨ l p = prize hT p)} := by
    convert hA.compl using 1
    ext p
    simp [A, low, Subtype.ext_iff]
  rw [ae_iff]
  by_contra hb
  let B := {p | ¬ (l p = low ∨ l p = prize hT p)}
  let X := fun p => ((u.ind (belief (economy R) F.F l p) (l p) : ℝ) : EReal) - gate hT (l p) p
  have ht : ∫⁻ p, (-X p).toENNReal ∂ R = ∞ := by
    have h : (∫⁻ p, B.indicator (fun _ => ∞) p ∂ R) = ∞ := by
      rw [lintegral_indicator hB, setLIntegral_const, ENNReal.top_mul hb]
    apply top_unique
    rw [← h]
    apply lintegral_mono
    intro p
    by_cases h : p ∈ B
    · have e : gate hT (l p) p = ⊤ := if_neg h
      simp [h, X, e]
    · simp [h]
  have he : agentObj S F u (gate hT) l = ⊥ := by
    change eExp R X = ⊥
    rw [eExp, if_pos ht]
  have h := hl.2 (fun _ => low) (isStoppingTime_const _ _)
  have hi : Integrable (indRV (economy R) F.F u (fun _ => low)) R := by
    have hμ : Integrable (belief (economy R) F.F (fun _ => low)) R := integrable_condExp
    exact (hμ.mul_const _).add (((integrable_const _).sub hμ).mul_const _)
  have h0 : agentObj S F u (gate hT) (fun _ => low) =
      (payVal (economy R) F.F u (fun _ => low) : EReal) := by
    simp only [agentObj, gate, true_or, if_true, sub_zero]
    exact expectation hi
  rw [he, h0] at h
  exact EReal.coe_ne_bot _ (le_bot_iff.mp h)

private lemma robust (S : Setting (economy R) levels) (hG : S.G = obs T Ω)
    (hb : IsLBar S (fun _ => low)) : SolvesD S (gate hT) := by
  refine ⟨gateValid hT S hG, fun φ _ => (boundD rfl S hb φ).trans ?_⟩
  refine le_iInf fun F => le_iInf₂ fun u _ => ?_
  have h : 0 ≤ outcome S F u (gate hT) := by
    unfold outcome
    split
    · rename_i he
      rw [lstar, dif_pos he]
      change 0 ≤ payVal (economy R) F.F value he.choose
      rw [(realize (economy R) _ _ he.choose_spec.1.1).2.2]
      apply integral_nonneg_of_ae
      filter_upwards [supported hT S F u _ he.choose_spec.1] with p hp
      change 0 ≤ 3 * ((he.choose p : ℝ) * state (draw p).1) - 2 * (he.choose p : ℝ)
      rcases hp with h|h
      · rw [h]; simp [low]
      · rw [h]
        by_cases hg : (draw p).1 = true
        · have ht := (hT (show (draw p).2 ∈ T from p.1.property.mp hg)).1
          simp [prize, state, hg]
          linarith
        · simp [prize, state, hg]
    · exact le_rfl
  exact_mod_cast h

private lemma informedRule (S : Setting (economy R) levels) :
    IsLStar S (informed S) value (gate hT) (prize hT) := by
  have hs : IsStopLevel (informed S).F (prize hT) :=
    fullStop S _ (fun x => by
      change MeasurableSet {p | (prize hT p : ℝ) ≤ (x : ℝ)}
      exact measurableSet_le (prizeMeas hT) measurable_const)
  refine ⟨⟨hs, ?_⟩, fun l hl => ?_⟩
  · intro l hl
    have hfull (r) (hr : IsStopLevel (informed S).F r) :
        belief (economy R) (informed S).F r = (economy R).θ := by
      apply fullBelief
      intro x
      have hm := IsStoppingTime.measurableSet_le hr x
      simp only [WithTop.coe_le_coe] at hm
      exact hm
    unfold agentObj
    rw [hfull _ hl, hfull _ hs]
    apply expectation_mono
    intro p
    have ht : gate hT (prize hT p) p = 0 := if_pos (Or.inr rfl)
    rw [ht, sub_zero]
    by_cases he : l p = low ∨ l p = prize hT p
    · rw [show gate hT (l p) p = 0 from if_pos he, sub_zero, EReal.coe_le_coe_iff]
      rcases he with h|h
      · rw [h]
        change value.ind (state (draw p).1) low ≤ value.ind (state (draw p).1) (prize hT p)
        by_cases hg : (draw p).1 = true
        · have hi : 0 ≤ (prize hT p : ℝ) := (prize hT p).property.1
          simpa [state, hg, value, StatePayoff.ind, low] using hi
        · simp [prize, state, hg, low]
      · rw [h]
    · rw [show gate hT (l p) p = ⊤ from if_neg he, EReal.sub_top]
      exact bot_le
  · filter_upwards [supported hT S (informed S) value l hl] with p hp
    rcases hp with h|h
    · exact h.le.trans (show low ≤ prize hT p from (prize hT p).property.1)
    · exact h.le

end gateOptimal

private theorem uniformCounterexample (P : Measure Ω) [IsProbabilityMeasure P] (ξ : Ω → ℝ)
    (hξ : Measurable ξ) (hlaw : P.map ξ = volume.restrict (Set.Icc 0 1)) :
    ¬ (∀ {Ω : Type u} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (φ : L.Lvl → Ω → EReal) (hφ : SolvesD S φ) (F : Learning S) (u : StatePayoff)
    (hu : u ∈ AgentPrefs M.v),
    ∀ᵐ ω ∂M.P, lstar S F u φ ω ≤ ℓbar ω) := by
  intro claim
  obtain ⟨T,hT,μ,hμ,Q,hQ,hmap⟩ := makeLaw
  have hR : (Q.prod P).map draw = coin.prod μ := by
    change (Q.prod P).map (Subtype.val ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_subtype_coe measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, hmap]
  let M := economy (Q.prod P)
  let S := market P ξ hξ hlaw Q hR
  have hi : Indep (MeasurableSpace.comap M.θ inferInstance) (S.G low) M.P := independence hR
  have hb := baseOptimal rfl (prior hR) S (fun _ => rfl) hi
  have hu : value ∈ AgentPrefs M.v := ⟨id, strictMono_id, convexOn_id convex_univ, rfl⟩
  have h := claim S _ hb (gate hT) (robust hT S rfl hb) (informed S) value hu
  have hs := informedRule hT S
  have he : ∃ l, IsLStar S (informed S) value (gate hT) l := ⟨_, hs⟩
  rw [lstar, dif_pos he] at h
  have hn : ∀ᵐ p ∂Q.prod P, M.θ p ≠ state true := by
    filter_upwards [h, he.choose_spec.2 _ hs.1] with p hp hg
    have hlow : (prize hT p : ℝ) ≤ 0 := hg.trans hp
    change state (draw p).1 ≠ state true
    intro ht
    have ht' : (draw p).1 = true := by cases e : (draw p).1 <;> simp [state, e] at ht ⊢
    have ht0 := (hT (show (draw p).2 ∈ T from p.1.property.mp ht')).1
    simp [prize, ht'] at hlow
    linarith
  apply statePos hR true
  rw [ae_iff] at hn
  simpa [Set.preimage, M] using hn

theorem solution : ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (φ : L.Lvl → Ω → EReal) (hφ : SolvesD S φ) (F : Learning S) (u : StatePayoff)
    (hu : u ∈ AgentPrefs M.v),
    ∀ᵐ ω ∂M.P, lstar S F u φ ω ≤ ℓbar ω) := by
  let P : Measure ℝ := volume.restrict (Set.Icc 0 1)
  letI : IsProbabilityMeasure P := ⟨by simp [P, Real.volume_Icc]⟩
  exact uniformCounterexample.{0} P id measurable_id (Measure.map_id)
