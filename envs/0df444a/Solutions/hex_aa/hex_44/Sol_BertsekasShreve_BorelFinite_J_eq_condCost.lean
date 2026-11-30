-- Prove2me | solution 1 for BertsekasShreve.BorelFinite.J_eq_condCost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T08:19:35.008713+00:00
-- url     : https://prove2.me/submissions/2ffd0ff5-1b66-4823-9a95-070b508426d2

import Mathlib
import Definitions.hex_02.hex_1c.Def_BertsekasShreve_BorelFinite_Model
import Definitions.hex_4c.hex_ad.Def_BertsekasShreve_BorelFinite_Policy
import Definitions.hex_bd.hex_76.Def_BertsekasShreve_BorelFinite_CondCost
import Theorems.hex_4d.hex_e0.Thm_BertsekasShreve_BorelFinite_prop7_46_umeasurable_lintegral

namespace BertsekasShreve.BorelFinite.JC

open MeasureTheory Set Filter Topology ENNReal
open BertsekasShreve.BorelFinite
open BertsekasShreve.FiniteHorizon (badd)

/-! ## Part 0: analytic sets are null measurable (copied from the accepted sketch of Prop. 8.2) -/

lemma au_cyl_of_nhds {σ : ℕ → ℕ} {U : Set (ℕ → ℕ)} (hU : U ∈ 𝓝 σ) :
    ∃ m, ∀ τ : ℕ → ℕ, (∀ i < m, τ i = σ i) → τ ∈ U := by
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨I, hI, t, ht, hsub⟩ := hU
  obtain ⟨m, hm⟩ := hI.bddAbove
  refine ⟨m+1, fun τ hτ => hsub ?_⟩
  intro i hi
  have : τ i = σ i := hτ i (Nat.lt_succ_of_le (hm hi))
  rw [this]; exact mem_of_mem_nhds (ht i)

lemma au_Kinf_compact (b : ℕ → ℕ) : IsCompact {σ : ℕ → ℕ | ∀ i, σ i ≤ b i} := by
  have : {σ : ℕ → ℕ | ∀ i, σ i ≤ b i} = Set.pi univ (fun i => Iic (b i)) := by ext; simp [Pi.le_def]
  rw [this]; exact isCompact_univ_pi (fun i => (Set.finite_Iic _).isCompact)

lemma au_cyl_open (σ : ℕ → ℕ) (n : ℕ) : IsOpen {τ : ℕ → ℕ | ∀ i < n, τ i = σ i} := by
  have : {τ : ℕ → ℕ | ∀ i < n, τ i = σ i} = (Iio n).pi (fun i => {σ i}) := by
    ext τ; simp [Set.mem_pi]
  rw [this]; exact isOpen_set_pi (Set.finite_Iio n) (fun i _ => isOpen_discrete _)

lemma au_eventually_sub (b : ℕ → ℕ) {U : Set (ℕ → ℕ)} (hU : IsOpen U)
    (hK : {σ : ℕ → ℕ | ∀ i, σ i ≤ b i} ⊆ U) :
    ∃ k, {σ : ℕ → ℕ | ∀ i < k, σ i ≤ b i} ⊆ U := by
  have key : ∀ σ ∈ {σ : ℕ → ℕ | ∀ i, σ i ≤ b i},
      ∃ m, ∀ τ : ℕ → ℕ, (∀ i < m, τ i = σ i) → τ ∈ U :=
    fun σ hσ => au_cyl_of_nhds (hU.mem_nhds (hK hσ))
  choose! m hm using key
  obtain ⟨F, hFK, hF, hcover⟩ := (au_Kinf_compact b).elim_finite_subcover_image
    (b := {σ : ℕ → ℕ | ∀ i, σ i ≤ b i})
    (c := fun σ => {τ : ℕ → ℕ | ∀ i < m σ, τ i = σ i})
    (fun σ _ => au_cyl_open σ (m σ))
    (fun σ hσ => mem_biUnion hσ (fun i _ => rfl))
  obtain ⟨k, hk⟩ := (hF.image m).bddAbove
  refine ⟨k, fun ρ hρ => ?_⟩
  let ρ' : ℕ → ℕ := fun i => if i < k then ρ i else 0
  have hρ' : ρ' ∈ {σ : ℕ → ℕ | ∀ i, σ i ≤ b i} := by
    intro i
    by_cases hi : i < k
    · simp only [ρ', if_pos hi]; exact hρ i hi
    · simp only [ρ', if_neg hi]; exact Nat.zero_le _
  have := hcover hρ'
  simp only [mem_iUnion, mem_setOf_eq] at this
  obtain ⟨σ, hσF, hagree⟩ := this
  have hmk : m σ ≤ k := hk (mem_image_of_mem m hσF)
  apply hm σ (hFK hσF) ρ
  intro i hi
  have h1 := hagree i hi
  have hik : i < k := lt_of_lt_of_le hi hmk
  simp only [ρ', if_pos hik] at h1
  exact h1

noncomputable def auSeqB (g : (ℕ → ℕ) → ℕ → ℕ) : ℕ → (ℕ → ℕ)
  | 0 => 0
  | k+1 => Function.update (auSeqB g k) k (g (auSeqB g k) k)

lemma auSeqB_agree (g : (ℕ → ℕ) → ℕ → ℕ) :
    ∀ n i, i < n → auSeqB g n i = auSeqB g (i+1) i := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    by_cases h : i = n
    · subst h; rfl
    · have hin : i < n := by omega
      show Function.update (auSeqB g n) n (g (auSeqB g n) n) i = _
      rw [Function.update_of_ne h]
      exact ih i hin

lemma au_analytic_inner {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (f : (ℕ → ℕ) → X)
    (hf : Continuous f) (ε : ℝ≥0∞) (hε : ε ≠ 0) :
    ∃ C : Set X, MeasurableSet C ∧ C ⊆ range f ∧ μ (range f) ≤ μ C + ε := by
  obtain ⟨δ, hδpos, hδsum⟩ := ENNReal.exists_pos_sum_of_countable hε ℕ
  let Kk : (ℕ → ℕ) → ℕ → Set (ℕ → ℕ) := fun b k => {σ | ∀ i < k, σ i ≤ b i}
  have step : ∀ b k, ∃ m, μ (f '' Kk b k) ≤
      μ (f '' Kk (Function.update b k m) (k+1)) + δ k := by
    intro b k
    have hU : Kk b k = ⋃ m, Kk (Function.update b k m) (k+1) := by
      ext σ
      simp only [Kk, mem_setOf_eq, mem_iUnion]
      constructor
      · intro h
        refine ⟨σ k, fun i hi => ?_⟩
        by_cases hik : i = k
        · subst hik; simp
        · rw [Function.update_of_ne hik]; exact h i (by omega)
      · rintro ⟨m, h⟩ i hi
        have := h i (by omega)
        rwa [Function.update_of_ne (by omega)] at this
    have hmono : Monotone (fun m => f '' Kk (Function.update b k m) (k+1)) := by
      intro m m' hmm' τ hτ
      obtain ⟨σ, hσ, rfl⟩ := hτ
      refine ⟨σ, fun i hi => ?_, rfl⟩
      have := hσ i hi
      by_cases hik : i = k
      · subst hik; simp only [Function.update_self] at this ⊢; omega
      · rwa [Function.update_of_ne hik] at this ⊢
    have hS : μ (f '' Kk b k) = ⨆ m, μ (f '' Kk (Function.update b k m) (k+1)) := by
      rw [hU, image_iUnion]; exact hmono.measure_iUnion
    set S := μ (f '' Kk b k) with hSdef
    by_cases hS0 : S = 0
    · exact ⟨0, by rw [hS0]; exact bot_le⟩
    have hlt : S - δ k < S :=
      ENNReal.sub_lt_self (measure_ne_top _ _) hS0 (by simpa using (hδpos k).ne')
    rw [hS] at hlt
    obtain ⟨m, hm⟩ := lt_iSup_iff.1 hlt
    refine ⟨m, ?_⟩
    rw [hS]
    exact (tsub_le_iff_right).1 hm.le |>.trans_eq' (by rw [← hS])
  choose g hg using step
  let B := auSeqB g
  let b : ℕ → ℕ := fun i => B (i+1) i
  have hKB : ∀ k, Kk (B k) k = Kk b k := by
    intro k; ext σ
    simp only [Kk, mem_setOf_eq]
    constructor
    · intro h i hi; exact le_of_le_of_eq (h i hi) (auSeqB_agree g k i hi)
    · intro h i hi; exact le_of_le_of_eq (h i hi) (auSeqB_agree g k i hi).symm
  have tele : ∀ k, μ (range f) ≤ μ (f '' Kk b k) + ∑ i ∈ Finset.range k, (δ i : ℝ≥0∞) := by
    intro k
    induction k with
    | zero =>
      have : Kk b 0 = univ := by ext σ; simp [Kk]
      simp [this, image_univ]
    | succ k ih =>
      refine ih.trans ?_
      rw [Finset.sum_range_succ, ← hKB k]
      have := hg (B k) k
      have hBk : B (k+1) = Function.update (B k) k (g (B k) k) := rfl
      rw [← hBk, hKB (k+1)] at this
      calc μ (f '' Kk (B k) k) + ∑ i ∈ Finset.range k, (δ i : ℝ≥0∞)
          ≤ (μ (f '' Kk b (k+1)) + δ k) + ∑ i ∈ Finset.range k, (δ i : ℝ≥0∞) :=
            add_le_add this le_rfl
        _ = _ := by ring
  have hsumle : ∀ k, ∑ i ∈ Finset.range k, (δ i : ℝ≥0∞) ≤ ε :=
    fun k => (ENNReal.sum_le_tsum _).trans hδsum.le
  refine ⟨⋂ k, closure (f '' Kk b k), MeasurableSet.iInter
    (fun k => isClosed_closure.measurableSet), ?_, ?_⟩
  · -- inclusion
    intro y hy
    by_contra hyA
    have hKc := au_Kinf_compact b
    have hyK : y ∉ f '' {σ : ℕ → ℕ | ∀ i, σ i ≤ b i} := fun h => hyA (image_subset_range _ _ h)
    obtain ⟨U, V, hUo, hVo, hyU, hKV, hUV⟩ :=
      SeparatedNhds.of_isCompact_isCompact isCompact_singleton (hKc.image hf)
        (disjoint_singleton_left.2 hyK)
    obtain ⟨k, hk⟩ := au_eventually_sub b (hVo.preimage hf)
      (fun σ hσ => hKV (mem_image_of_mem f hσ))
    have h1 : f '' Kk b k ⊆ V := by
      rintro _ ⟨σ, hσ, rfl⟩; exact hk hσ
    have hd : Disjoint U (closure (f '' Kk b k)) :=
      (hUV.mono_right h1).closure_right hUo
    have hyc : y ∈ closure (f '' Kk b k) := mem_iInter.1 hy k
    exact hd.ne_of_mem (hyU rfl) hyc rfl
  · have hanti : Antitone (fun k => closure (f '' Kk b k)) := by
      intro k k' hkk'
      apply closure_mono
      rintro _ ⟨σ, hσ, rfl⟩
      exact ⟨σ, fun i hi => hσ i (lt_of_lt_of_le hi hkk'), rfl⟩
    rw [hanti.measure_iInter (fun k => isClosed_closure.measurableSet.nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩, ENNReal.iInf_add]
    refine le_iInf fun k => ?_
    exact (tele k).trans (add_le_add (measure_mono subset_closure) (hsumle k))

lemma au_null_of_inner {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (A : Set X)
    (h : ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ C, MeasurableSet C ∧ C ⊆ A ∧ μ A ≤ μ C + ε) :
    NullMeasurableSet A μ := by
  have h' : ∀ n : ℕ, ∃ C, MeasurableSet C ∧ C ⊆ A ∧ μ A ≤ μ C + (n : ℝ≥0∞)⁻¹ :=
    fun n => h _ (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
  choose C hCm hCA hCμ using h'
  let S := ⋃ n, C n
  have hSm : MeasurableSet S := MeasurableSet.iUnion hCm
  have hSA : S ⊆ A := iUnion_subset hCA
  have hle : μ A ≤ μ S := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (a := (ε : ℝ≥0∞)) (by simpa using hε.ne')
    calc μ A ≤ μ (C n) + (n : ℝ≥0∞)⁻¹ := hCμ n
      _ ≤ μ S + ε := add_le_add (measure_mono (subset_iUnion C n)) hn.le
  have h0 : μ (A \ S) = 0 := by
    have hT : μ (toMeasurable μ A \ S) = 0 := by
      rw [measure_diff ((subset_toMeasurable μ A).trans' hSA |> fun h => h)
        hSm.nullMeasurableSet (measure_ne_top _ _), measure_toMeasurable]
      exact tsub_eq_zero_of_le hle
    exact measure_mono_null (diff_subset_diff_left (subset_toMeasurable μ A)) hT
  have : A = S ∪ (A \ S) := (union_diff_cancel hSA).symm
  rw [this]
  exact hSm.nullMeasurableSet.union (NullMeasurableSet.of_null h0)


lemma bf_t2 {X : Type*} [TopologicalSpace X] [BertsekasShreve.AnalyticSelection.IsBorelSpace X] :
    T2Space X := by
  obtain ⟨Z, _, _, _, B, _, ⟨e⟩⟩ :=
    BertsekasShreve.AnalyticSelection.IsBorelSpace.exists_homeomorph_borel (X := X)
  exact e.isEmbedding.t2Space

lemma bf_analytic_null {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (A : Set X)
    (hA : AnalyticSet A) : NullMeasurableSet A μ := by
  rw [AnalyticSet] at hA
  rcases hA with hA | ⟨f, hf, rfl⟩
  · subst hA; exact nullMeasurableSet_empty
  · exact au_null_of_inner μ _ (fun ε hε => au_analytic_inner μ f hf ε hε)

lemma bf_section_analytic {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    {A : Set (X × Y)} (hA : AnalyticSet A) (x : X) : AnalyticSet {y | (x, y) ∈ A} := by
  rw [AnalyticSet] at hA
  rcases hA with hA | ⟨φ, hφ, rfl⟩
  · subst hA; simp [AnalyticSet]
  · have hF : IsClosed {σ : ℕ → ℕ | (φ σ).1 = x} :=
      isClosed_eq (continuous_fst.comp hφ) continuous_const
    have := (hF.analyticSet).image_of_continuous (continuous_snd.comp hφ)
    convert this using 1
    ext y
    simp only [mem_setOf_eq, mem_range, mem_image, Function.comp_apply]
    constructor
    · rintro ⟨σ, hσ⟩; exact ⟨σ, by rw [hσ], by rw [hσ]⟩
    · rintro ⟨σ, h1, h2⟩; exact ⟨σ, Prod.ext h1 h2⟩


/-! ## Part 1: universally measurable functions -/

lemma le_universalSigma (X : Type*) [m : MeasurableSpace X] : m ≤ universalSigma X :=
  fun _ hs _ _ => hs.nullMeasurableSet

lemma umeas_of_meas {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y}
    (hf : Measurable f) : UMeasurable f := hf.mono (le_universalSigma X) le_rfl

lemma umeas_comp {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {f : Y → Z} (hf : UMeasurable f) {g : X → Y} (hg : Measurable g) : UMeasurable (f ∘ g) := by
  intro s hs p hp
  haveI : IsProbabilityMeasure (p.map g) := Measure.isProbabilityMeasure_map hg.aemeasurable
  exact (hf hs (p.map g) inferInstance).preimage (hg.quasiMeasurePreserving p)

lemma umeas_comp' {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {f : X → Y} (hf : UMeasurable f) {g : Y → Z} (hg : Measurable g) : UMeasurable (g ∘ f) :=
  @Measurable.comp _ _ _ (universalSigma X) _ _ _ _ hg hf

lemma umeas_add {X : Type*} [MeasurableSpace X] {f g : X → ℝ≥0∞} (hf : UMeasurable f)
    (hg : UMeasurable g) : UMeasurable (fun x => f x + g x) :=
  show Measurable[universalSigma X] (fun x => f x + g x) from
    Measurable.add (m := universalSigma X) hf hg

lemma umeas_aem {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z]
    {g : X → Z} (hg : UMeasurable g) (p : Measure X) [hp : IsProbabilityMeasure p] :
    AEMeasurable g p :=
  (show NullMeasurable g p from fun _ hs => hg hs p hp).aemeasurable

/-- A `UMKernel` from a measurable family of probability measures. -/
noncomputable def umkOf {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : X → Measure Y) (hκ : Measurable κ) (hp : ∀ x, IsProbabilityMeasure (κ x)) :
    UMKernel X Y :=
  ⟨κ, hp, fun B hB => umeas_of_meas (Measure.measurable_coe hB |>.comp hκ)⟩

/-- An `EReal`-valued function with universally measurable strict sublevel sets is universally
measurable. -/
lemma umeas_of_lt {X : Type*} [MeasurableSpace X] (f : X → EReal)
    (h : ∀ c : ℝ, MeasurableSet[universalSigma X] {u | f u < (c : EReal)}) : UMeasurable f := by
  have key : ∀ c : EReal, MeasurableSet[universalSigma X] (f ⁻¹' Iio c) := by
    intro c
    induction c using EReal.rec with
    | bot => simp only [Iio_bot, preimage_empty]; exact @MeasurableSet.empty _ (universalSigma X)
    | top =>
      have : f ⁻¹' Iio ⊤ = ⋃ n : ℕ, {u | f u < ((n : ℝ) : EReal)} := by
        ext u; simp only [mem_preimage, mem_Iio, mem_iUnion, mem_setOf_eq]
        constructor
        · intro hu
          induction h' : f u using EReal.rec with
          | bot => exact ⟨0, by simp⟩
          | top => rw [h'] at hu; exact absurd hu (lt_irrefl _)
          | coe r =>
            obtain ⟨n, hn⟩ := exists_nat_gt r
            exact ⟨n, by exact_mod_cast hn⟩
        · rintro ⟨n, hn⟩; exact hn.trans (EReal.coe_lt_top _)
      rw [this]; exact @MeasurableSet.iUnion _ _ (universalSigma X) _ _ (fun n => h n)
    | coe c => exact h c
  letI : MeasurableSpace X := universalSigma X
  exact measurable_of_Iio key

/-! ## Part 2: facts about the model -/

lemma bf_scnd {X : Type*} [TopologicalSpace X] [BertsekasShreve.AnalyticSelection.IsBorelSpace X] :
    SecondCountableTopology X := by
  obtain ⟨Z, _, _, _, B, _, ⟨e⟩⟩ :=
    BertsekasShreve.AnalyticSelection.IsBorelSpace.exists_homeomorph_borel (X := X)
  exact e.secondCountableTopology

variable {S C W : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [TopologicalSpace C] [MeasurableSpace C] [MeasurableSpace W]

lemma t_meas (M : Model S C W) : Measurable (fun z : S × C => M.t z) := by
  haveI := M.p_markov
  refine Measure.measurable_of_measurable_coe _ (fun B hB => ?_)
  have hf : ∀ z : S × C, Measurable (fun w => M.f (z.1, z.2, w)) :=
    fun z => M.f_measurable.comp (by fun_prop)
  have : (fun z => M.t z B) = fun z => M.p z
      (Prod.mk z ⁻¹' {q : (S × C) × W | M.f (q.1.1, q.1.2, q.2) ∈ B}) := by
    funext z; simp only [Model.t]; rw [Measure.map_apply (hf z) hB]; rfl
  rw [this]
  exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left
    (hB.preimage (M.f_measurable.comp (by fun_prop)))

instance t_prob (M : Model S C W) (z : S × C) : IsProbabilityMeasure (M.t z) := by
  haveI := M.p_markov
  unfold Model.t
  exact Measure.isProbabilityMeasure_map (M.f_measurable.comp (by fun_prop)).aemeasurable

lemma kernel_eq (M : Model S C W) (π : Policy M) {n : ℕ} (hn : n < M.N) (h : Hist S C n) :
    π.kernel n h = (π.μ ⟨n, hn⟩).toFun h := by
  simp only [Policy.kernel, dif_pos hn]

lemma kernel_prob (M : Model S C W) (π : Policy M) {n : ℕ} (hn : n < M.N) (h : Hist S C n) :
    IsProbabilityMeasure (π.kernel n h) := by
  rw [kernel_eq M π hn]; exact (π.μ ⟨n, hn⟩).isProb h

lemma stateLaw_prob (M : Model S C W) (p : Measure S) [IsProbabilityMeasure p] :
    ∀ n ω, IsProbabilityMeasure (stateLaw M p n ω)
  | 0, _ => by simp only [stateLaw]; infer_instance
  | _ + 1, _ => by simp only [stateLaw]; infer_instance

lemma stateLaw_meas (M : Model S C W) (p : Measure S) :
    ∀ n, Measurable (fun ω : Fin n → S × C => stateLaw M p n ω)
  | 0 => by simp only [stateLaw]; exact measurable_const
  | n + 1 => by
    simp only [stateLaw]
    exact (t_meas M).comp (measurable_pi_apply _)

lemma snoc_meas (n : ℕ) :
    Measurable (fun z : (Fin n → S × C) × (S × C) => Fin.snoc (α := fun _ => S × C) z.1 z.2) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]; exact measurable_snd
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst

lemma U_ae (M : Model S C W) [T2Space S] [T2Space C] [OpensMeasurableSpace C] (x : S)
    (ν : Measure C) [IsProbabilityMeasure ν] (hν : ν (M.U x) = 1) : ∀ᵐ u ∂ν, u ∈ M.U x := by
  have hU : NullMeasurableSet (M.U x) ν :=
    bf_analytic_null ν _ (bf_section_analytic M.Γ_analytic x)
  have hc : ν (M.U x)ᶜ = 0 := (prob_compl_eq_zero_iff₀ hU).2 hν
  exact mem_ae_iff.2 hc

lemma kernel_ae_U (M : Model S C W) [T2Space S] [T2Space C] [OpensMeasurableSpace C]
    (π : Policy M) {n : ℕ} (hn : n < M.N) (h : Hist S C n) :
    ∀ᵐ u ∂(π.kernel n h), u ∈ M.U h.2 := by
  haveI := kernel_prob M π hn h
  refine U_ae M h.2 _ ?_
  rw [kernel_eq M π hn]; exact π.feasible ⟨n, hn⟩ h

/-! ## Part 3: the iterated path integral -/

/-- A path segment is feasible if every control lies in its constraint set. -/
def Feas (M : Model S C W) {n : ℕ} (ω : Fin n → S × C) : Prop := ∀ k, (ω k).2 ∈ M.U (ω k).1

lemma feas_snoc (M : Model S C W) {n : ℕ} {ω : Fin n → S × C} (hω : Feas M ω) {x : S} {u : C}
    (hu : u ∈ M.U x) : Feas M (Fin.snoc (α := fun _ => S × C) ω (x, u)) := by
  intro k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp only [Fin.snoc_last]; exact hu
  · simp only [Fin.snoc_castSucc]; exact hω j

lemma pathInt_succ (M : Model S C W) (π : Policy M) (p : Measure S) (n : ℕ)
    (h : (Fin (n + 1) → S × C) → ℝ≥0∞) :
    pathInt M π p (n + 1) h = pathInt M π p n (fun ω =>
      ∫⁻ x, ∫⁻ u, h (Fin.snoc (α := fun _ => S × C) ω (x, u)) ∂(π.kernel n (ω, x))
        ∂(stateLaw M p n ω)) := rfl

lemma pathInt_congr_feas (M : Model S C W) [T2Space S] [T2Space C] [OpensMeasurableSpace C]
    (π : Policy M) (p : Measure S) : ∀ n, n ≤ M.N → ∀ F G : (Fin n → S × C) → ℝ≥0∞,
      (∀ ω, Feas M ω → F ω = G ω) → pathInt M π p n F = pathInt M π p n G
  | 0, _, _, _, h => h _ (fun k => k.elim0)
  | n + 1, hn, F, G, h => by
    rw [pathInt_succ, pathInt_succ]
    apply pathInt_congr_feas M π p n (by omega)
    intro ω hω
    refine lintegral_congr fun x => lintegral_congr_ae ?_
    filter_upwards [kernel_ae_U M π (by omega : n < M.N) (ω, x)] with u hu
    exact h _ (feas_snoc M hω hu)

lemma pathInt_mono (M : Model S C W) (π : Policy M) (p : Measure S) : ∀ n,
    ∀ F G : (Fin n → S × C) → ℝ≥0∞, (∀ ω, F ω ≤ G ω) → pathInt M π p n F ≤ pathInt M π p n G
  | 0, _, _, h => h _
  | n + 1, F, G, h => by
    rw [pathInt_succ, pathInt_succ]
    exact pathInt_mono M π p n _ _ fun ω =>
      lintegral_mono fun x => lintegral_mono fun u => h _

lemma pathInt_const_mul (M : Model S C W) (π : Policy M) (p : Measure S) (c : ℝ≥0∞)
    (hc : c ≠ ⊤) : ∀ n, ∀ F : (Fin n → S × C) → ℝ≥0∞,
      pathInt M π p n (fun ω => c * F ω) = c * pathInt M π p n F
  | 0, _ => rfl
  | n + 1, F => by
    rw [pathInt_succ, pathInt_succ, ← pathInt_const_mul M π p c hc n]
    congr 1; funext ω
    rw [← lintegral_const_mul' _ _ hc]
    refine lintegral_congr fun x => ?_
    rw [← lintegral_const_mul' _ _ hc]

lemma inner_umeas (M : Model S C W) [MeasurableSpace.CountablyGenerated C] (π : Policy M)
    {n : ℕ} (hn : n < M.N) {F : (Fin (n + 1) → S × C) → ℝ≥0∞} (hF : UMeasurable F) :
    UMeasurable (fun h : Hist S C n =>
      ∫⁻ u, F (Fin.snoc (α := fun _ => S × C) h.1 (h.2, u)) ∂(π.kernel n h)) := by
  have hm : Measurable (fun z : Hist S C n × C =>
      Fin.snoc (α := fun _ => S × C) z.1.1 (z.1.2, z.2)) :=
    (snoc_meas n).comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have := prop7_46_umeasurable_lintegral (π.μ ⟨n, hn⟩)
    (fun z : Hist S C n × C => F (Fin.snoc (α := fun _ => S × C) z.1.1 (z.1.2, z.2)))
    (umeas_comp hF hm)
  simpa only [kernel_eq M π hn] using this

lemma Lop_umeas (M : Model S C W) [MeasurableSpace.CountablyGenerated S]
    [MeasurableSpace.CountablyGenerated C] (π : Policy M) (p : Measure S)
    [IsProbabilityMeasure p] {n : ℕ} (hn : n < M.N) {F : (Fin (n + 1) → S × C) → ℝ≥0∞}
    (hF : UMeasurable F) :
    UMeasurable (fun ω : Fin n → S × C =>
      ∫⁻ x, ∫⁻ u, F (Fin.snoc (α := fun _ => S × C) ω (x, u)) ∂(π.kernel n (ω, x))
        ∂(stateLaw M p n ω)) := by
  have hG := inner_umeas M π hn hF
  exact prop7_46_umeasurable_lintegral
    (umkOf (stateLaw M p n) (stateLaw_meas M p n) (stateLaw_prob M p n)) _ hG

lemma pathInt_add (M : Model S C W) [MeasurableSpace.CountablyGenerated S]
    [MeasurableSpace.CountablyGenerated C] (π : Policy M) (p : Measure S)
    [IsProbabilityMeasure p] : ∀ n, n ≤ M.N → ∀ F G : (Fin n → S × C) → ℝ≥0∞, UMeasurable F →
      pathInt M π p n (fun ω => F ω + G ω) = pathInt M π p n F + pathInt M π p n G
  | 0, _, _, _, _ => rfl
  | n + 1, hn, F, G, hF => by
    have hn' : n < M.N := by omega
    rw [pathInt_succ, pathInt_succ, pathInt_succ,
      ← pathInt_add M π p n (by omega) _ _ (Lop_umeas M π p hn' hF)]
    congr 1; funext ω
    haveI := stateLaw_prob M p n ω
    have hG := inner_umeas M π hn' hF
    have hm : Measurable (fun x : S => ((ω, x) : Hist S C n)) := measurable_prodMk_left
    have hA : AEMeasurable (fun x : S => ∫⁻ u, F (Fin.snoc (α := fun _ => S × C) ω (x, u))
        ∂(π.kernel n ((ω, x) : Hist S C n))) (stateLaw M p n ω) :=
      umeas_aem (umeas_comp hG hm) _
    rw [← lintegral_add_left' hA]
    refine lintegral_congr fun x => ?_
    haveI := kernel_prob M π hn' ((ω, x) : Hist S C n)
    have hm2 : Measurable (fun u : C => Fin.snoc (α := fun _ => S × C) ω (x, u)) :=
      (snoc_meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hB : AEMeasurable (fun u : C => F (Fin.snoc (α := fun _ => S × C) ω (x, u)))
        (π.kernel n ((ω, x) : Hist S C n)) := umeas_aem (umeas_comp hF hm2) _
    exact lintegral_add_left' hB _

lemma pathInt_sum (M : Model S C W) [MeasurableSpace.CountablyGenerated S]
    [MeasurableSpace.CountablyGenerated C] (π : Policy M) (p : Measure S)
    [IsProbabilityMeasure p] {n : ℕ} (hn : n ≤ M.N) {ι : Type*} (s : Finset ι)
    (F : ι → (Fin n → S × C) → ℝ≥0∞) (hF : ∀ i ∈ s, UMeasurable (F i)) :
    pathInt M π p n (fun ω => ∑ i ∈ s, F i ω) = ∑ i ∈ s, pathInt M π p n (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := pathInt_const_mul M π p 0 ENNReal.zero_ne_top n (fun _ => 0)
    simpa using this
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [pathInt_add M π p n hn _ _ (hF i (Finset.mem_insert_self _ _)),
      ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))]

/-! ## Part 4: nonnegative conditional integrals and the forward identity -/

/-- The conditional expected value of `∑_{k=n}^{n+j-1} a_k(x_k,u_k)` given a history of length `n`. -/
noncomputable def condInt (M : Model S C W) (π : Policy M) (a : ℕ → S × C → ℝ≥0∞) :
    (j n : ℕ) → Hist S C n → ℝ≥0∞
  | 0, _, _ => 0
  | j + 1, n, h => ∫⁻ u, (a n (h.2, u) + ∫⁻ y, condInt M π a j (n + 1)
      ((Fin.snoc (α := fun _ => S × C) h.1 (h.2, u), y) : Hist S C (n + 1)) ∂(M.t (h.2, u)))
      ∂(π.kernel n h)

lemma condInt_succ (M : Model S C W) (π : Policy M) (a : ℕ → S × C → ℝ≥0∞) (j n : ℕ)
    (h : Hist S C n) : condInt M π a (j + 1) n h = ∫⁻ u, (a n (h.2, u) + ∫⁻ y, condInt M π a j
      (n + 1) ((Fin.snoc (α := fun _ => S × C) h.1 (h.2, u), y) : Hist S C (n + 1))
        ∂(M.t (h.2, u))) ∂(π.kernel n h) := rfl

lemma lint_add_const {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (c : ℝ≥0∞) (f : X → ℝ≥0∞) : ∫⁻ x, (c + f x) ∂ν = c + ∫⁻ x, f x ∂ν := by
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]

/-- The partial sums used in the forward identity. -/
noncomputable def fwdP (M : Model S C W) (π : Policy M) (x : S) (a : ℕ → S × C → ℝ≥0∞) (K : ℕ)
    (n : ℕ) (ω : Fin n → S × C) : ℝ≥0∞ :=
  (∑ k : Fin n, if (k : ℕ) < K then a k (ω k) else 0) +
    ∫⁻ y, condInt M π a (K - n) n ((ω, y) : Hist S C n) ∂(stateLaw M (Measure.dirac x) n ω)

lemma fwdP_step (M : Model S C W) (π : Policy M) (x : S) (a : ℕ → S × C → ℝ≥0∞) (K : ℕ)
    {n : ℕ} (hn : n < M.N) (ω : Fin n → S × C) :
    (∫⁻ x', ∫⁻ u, fwdP M π x a K (n + 1) (Fin.snoc (α := fun _ => S × C) ω (x', u))
      ∂(π.kernel n ((ω, x') : Hist S C n)) ∂(stateLaw M (Measure.dirac x) n ω)) =
      fwdP M π x a K n ω := by
  haveI := stateLaw_prob M (Measure.dirac x) n ω
  have e1 : ∀ x' u, fwdP M π x a K (n + 1) (Fin.snoc (α := fun _ => S × C) ω (x', u)) =
      (∑ k : Fin n, if (k : ℕ) < K then a k (ω k) else 0) +
        ((if n < K then a n (x', u) else 0) +
          ∫⁻ y, condInt M π a (K - (n + 1)) (n + 1)
            ((Fin.snoc (α := fun _ => S × C) ω (x', u), y) : Hist S C (n + 1)) ∂(M.t (x', u))) := by
    intro x' u
    simp only [fwdP, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.coe_castSucc,
      Fin.val_last, stateLaw]
    rw [add_assoc]
  simp_rw [e1]
  have e2 : ∀ x', ∫⁻ u, ((∑ k : Fin n, if (k : ℕ) < K then a k (ω k) else 0) +
        ((if n < K then a n (x', u) else 0) +
          ∫⁻ y, condInt M π a (K - (n + 1)) (n + 1)
            ((Fin.snoc (α := fun _ => S × C) ω (x', u), y) : Hist S C (n + 1)) ∂(M.t (x', u))))
        ∂(π.kernel n ((ω, x') : Hist S C n)) =
      (∑ k : Fin n, if (k : ℕ) < K then a k (ω k) else 0) +
        condInt M π a (K - n) n ((ω, x') : Hist S C n) := by
    intro x'
    haveI := kernel_prob M π hn ((ω, x') : Hist S C n)
    rw [lint_add_const]
    congr 1
    by_cases hK : n < K
    · obtain ⟨j, hj⟩ : ∃ j, K - n = j + 1 := ⟨K - n - 1, by omega⟩
      rw [hj, show K - (n + 1) = j by omega]
      simp only [if_pos hK]
      rfl
    · rw [show K - n = 0 by omega, show K - (n + 1) = 0 by omega]
      simp [condInt, if_neg hK]
  simp_rw [e2]
  rw [lint_add_const]
  rfl

lemma forward_identity (M : Model S C W) [MeasurableSingletonClass S] (π : Policy M) (x : S)
    (a : ℕ → S × C → ℝ≥0∞) (K : ℕ) (hKN : K ≤ M.N) :
    pathInt M π (Measure.dirac x) M.N (fun ω => ∑ k : Fin M.N, if (k : ℕ) < K then a k (ω k) else 0)
      = condInt M π a K 0 ((Fin.elim0, x) : Hist S C 0) := by
  have key : ∀ n, n ≤ M.N → pathInt M π (Measure.dirac x) n (fwdP M π x a K n) =
      condInt M π a K 0 ((Fin.elim0, x) : Hist S C 0) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [pathInt, fwdP, Finset.univ_eq_empty, Finset.sum_empty, zero_add, Nat.sub_zero,
        stateLaw]
      rw [lintegral_dirac]
    | succ n ih =>
      intro hn
      rw [pathInt_succ]
      have : (fun ω => ∫⁻ x', ∫⁻ u, fwdP M π x a K (n + 1)
          (Fin.snoc (α := fun _ => S × C) ω (x', u)) ∂(π.kernel n ((ω, x') : Hist S C n))
            ∂(stateLaw M (Measure.dirac x) n ω)) = fwdP M π x a K n :=
        funext fun ω => fwdP_step M π x a K (by omega) ω
      rw [this]; exact ih (by omega)
  rw [← key M.N le_rfl]
  congr 1; funext ω
  simp [fwdP, show K - M.N = 0 by omega, condInt]

/-! ## Part 5: congruence and universal measurability of `condInt` -/

lemma condInt_congr (M : Model S C W) [T2Space S] [T2Space C] [OpensMeasurableSpace C]
    (π : Policy M) (a b : ℕ → S × C → ℝ≥0∞) (hab : ∀ n z, z ∈ M.Γ → a n z = b n z) :
    ∀ j n (h : Hist S C n), condInt M π a j n h = condInt M π b j n h
  | 0, _, _ => rfl
  | j + 1, n, h => by
    rw [condInt_succ, condInt_succ]
    by_cases hn : n < M.N
    · refine lintegral_congr_ae ?_
      filter_upwards [kernel_ae_U M π hn h] with u hu
      rw [hab n _ hu]
      congr 1
      exact lintegral_congr fun y => condInt_congr M π a b hab j (n + 1) _
    · simp [Policy.kernel, dif_neg hn]

lemma hist_snoc_meas (n : ℕ) : Measurable (fun w : (Hist S C n × C) × S =>
    ((Fin.snoc (α := fun _ => S × C) w.1.1.1 (w.1.1.2, w.1.2), w.2) : Hist S C (n + 1))) :=
  ((snoc_meas n).comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
    ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)))).prodMk measurable_snd

lemma condInt_umeas (M : Model S C W) [MeasurableSpace.CountablyGenerated S]
    [MeasurableSpace.CountablyGenerated C] (π : Policy M) (a : ℕ → S × C → ℝ≥0∞)
    (ha : ∀ n, UMeasurable (a n)) : ∀ j n, UMeasurable (condInt M π a j n)
  | 0, n => by
    have : condInt M π a 0 n = fun _ => 0 := rfl
    rw [this]; exact umeas_of_meas measurable_const
  | j + 1, n => by
    by_cases hn : n < M.N
    · have hT : Measurable (fun z : Hist S C n × C => M.t (z.1.2, z.2)) :=
        (t_meas M).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      have hI := prop7_46_umeasurable_lintegral
        (umkOf (fun z : Hist S C n × C => M.t (z.1.2, z.2)) hT (fun _ => inferInstance))
        (fun w : (Hist S C n × C) × S => condInt M π a j (n + 1)
          ((Fin.snoc (α := fun _ => S × C) w.1.1.1 (w.1.1.2, w.1.2), w.2) : Hist S C (n + 1)))
        (umeas_comp (condInt_umeas M π a ha j (n + 1)) (hist_snoc_meas n))
      have hA : UMeasurable (fun z : Hist S C n × C => a n (z.1.2, z.2)) :=
        umeas_comp (ha n) ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      have hsum := umeas_add hA hI
      have := prop7_46_umeasurable_lintegral (π.μ ⟨n, hn⟩) _ hsum
      have e : condInt M π a (j + 1) n = fun h : Hist S C n => ∫⁻ u, (a n (h.2, u) +
          ∫⁻ y, condInt M π a j (n + 1)
            ((Fin.snoc (α := fun _ => S × C) h.1 (h.2, u), y) : Hist S C (n + 1))
            ∂(M.t (h.2, u))) ∂((π.μ ⟨n, hn⟩).toFun h) := by
        funext h; rw [condInt_succ, kernel_eq M π hn]
      rw [e]; exact this
    · have : condInt M π a (j + 1) n = fun _ => 0 := by
        funext h; simp [condInt_succ, Policy.kernel, dif_neg hn]
      rw [this]; exact umeas_of_meas measurable_const


/-! ## Part 6: extended-real arithmetic -/

lemma tE (r : ℝ) : ((r : EReal)).toENNReal = ENNReal.ofReal r := by
  rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top r), EReal.toReal_coe]

lemma toENNReal_coe_mul_pos {c : ℝ} (hc : 0 < c) (e : EReal) :
    (((c : ℝ) : EReal) * e).toENNReal = ENNReal.ofReal c * e.toENNReal := by
  induction e using EReal.rec with
  | bot => simp [EReal.coe_mul_bot_of_pos hc]
  | top => simp [EReal.coe_mul_top_of_pos hc, hc]
  | coe r =>
    rw [← EReal.coe_mul, tE, tE, ENNReal.ofReal_mul hc.le]

lemma toENNReal_neg_coe_mul_pos {c : ℝ} (hc : 0 < c) (e : EReal) :
    (-(((c : ℝ) : EReal) * e)).toENNReal = ENNReal.ofReal c * (-e).toENNReal := by
  rw [← mul_neg, toENNReal_coe_mul_pos hc]

lemma sub_parts (A B : ℝ≥0∞) (h : A ≠ ⊤ ∨ B ≠ ⊤) :
    ((A : EReal) - B).toENNReal + B = (-((A : EReal) - B)).toENNReal + A := by
  induction A using ENNReal.recTopCoe with
  | top =>
    have hB : B ≠ ⊤ := by simpa using h
    lift B to NNReal using hB
    simp
  | coe a =>
    induction B using ENNReal.recTopCoe with
    | top => simp
    | coe b =>
      have e1 : ((a : ℝ≥0∞) : EReal) - ((b : ℝ≥0∞) : EReal) = (((a : ℝ) - b : ℝ) : EReal) := by
        rw [EReal.coe_nnreal_eq_coe_real, EReal.coe_nnreal_eq_coe_real, EReal.coe_sub]
      rw [e1, ← EReal.coe_neg, tE, tE]
      rw [← ENNReal.ofReal_coe_nnreal (p := a), ← ENNReal.ofReal_coe_nnreal (p := b)]
      rcases le_total (a : ℝ) b with hab | hab
      · rw [ENNReal.ofReal_of_nonpos (by linarith : (a : ℝ) - b ≤ 0), zero_add,
          ← ENNReal.ofReal_add (by linarith) a.coe_nonneg]
        congr 1; ring
      · rw [ENNReal.ofReal_of_nonpos (by linarith : -((a : ℝ) - b) ≤ 0), zero_add,
          ← ENNReal.ofReal_add (by linarith) b.coe_nonneg]
        congr 1; ring


lemma esub_fin {A B : ℝ≥0∞} (hA : A ≠ ⊤) (hB : B ≠ ⊤) :
    (A : EReal) - B = ((A.toReal - B.toReal : ℝ) : EReal) := by
  rw [EReal.coe_sub, EReal.coe_ennreal_toReal hA, EReal.coe_ennreal_toReal hB]

lemma final_arith {a b p q : ℝ≥0∞} (h : a + q = b + p) (hb : b ≤ q) (ha : a ≤ p)
    (hpq : p ≠ ⊤ ∨ q ≠ ⊤) :
    (if a = ⊤ then ⊤ else (a : EReal) - b) = (p : EReal) - q := by
  by_cases hp : p = ⊤
  · have hq : q ≠ ⊤ := by simpa [hp] using hpq
    have ha' : a = ⊤ := by
      rw [hp, add_top] at h
      by_contra ha'
      exact (ENNReal.add_ne_top.2 ⟨ha', hq⟩) h
    rw [if_pos ha', hp]
    lift q to NNReal using hq
    simp
  · have ha' : a ≠ ⊤ := ne_top_of_le_ne_top hp ha
    rw [if_neg ha']
    rcases eq_or_ne q ⊤ with rfl | hq
    · have : b = ⊤ := by
        rw [add_top] at h
        by_contra hb'
        exact (ENNReal.add_ne_top.2 ⟨hb', hp⟩) h.symm
      subst this
      lift a to NNReal using ha'
      lift p to NNReal using hp
      simp
    · have hb' : b ≠ ⊤ := ne_top_of_le_ne_top hq hb
      rw [esub_fin ha' hb', esub_fin hp hq, EReal.coe_eq_coe_iff]
      have := congrArg ENNReal.toReal h
      rw [ENNReal.toReal_add ha' hq, ENNReal.toReal_add hb' hp] at this
      linarith

lemma pos_sub_le (A B : ℝ≥0∞) : ((A : EReal) - B).toENNReal ≤ A := by
  rcases eq_or_ne A ⊤ with rfl | hA
  · exact le_top
  rcases eq_or_ne B ⊤ with rfl | hB
  · lift A to NNReal using hA; simp
  rw [esub_fin hA hB, tE]
  calc ENNReal.ofReal (A.toReal - B.toReal) ≤ ENNReal.ofReal A.toReal :=
        ENNReal.ofReal_le_ofReal (by linarith [ENNReal.toReal_nonneg (a := B)])
    _ = A := ENNReal.ofReal_toReal hA

lemma neg_sub_le (A B : ℝ≥0∞) : (-((A : EReal) - B)).toENNReal ≤ B := by
  rcases eq_or_ne B ⊤ with rfl | hB
  · exact le_top
  rcases eq_or_ne A ⊤ with rfl | hA
  · lift B to NNReal using hB; simp
  rw [esub_fin hA hB, ← EReal.coe_neg, tE]
  calc ENNReal.ofReal (-(A.toReal - B.toReal)) ≤ ENNReal.ofReal B.toReal :=
        ENNReal.ofReal_le_ofReal (by linarith [ENNReal.toReal_nonneg (a := A)])
    _ = B := ENNReal.ofReal_toReal hB

/-- Extended integral of a difference. -/
lemma extInt_sub {X : Type*} [MeasurableSpace X] (ν : Measure X) {A B : X → ℝ≥0∞}
    (hA : AEMeasurable A ν) (hB : AEMeasurable B ν)
    (hfin : ∫⁻ x, A x ∂ν ≠ ⊤ ∨ ∫⁻ x, B x ∂ν ≠ ⊤) :
    extInt (fun φ => ∫⁻ x, φ x ∂ν) (fun x => (A x : EReal) - B x) =
      ((∫⁻ x, A x ∂ν : ℝ≥0∞) : EReal) - (∫⁻ x, B x ∂ν : ℝ≥0∞) := by
  have hae : ∀ᵐ x ∂ν, A x ≠ ⊤ ∨ B x ≠ ⊤ := by
    rcases hfin with h | h
    · filter_upwards [ae_lt_top' hA h] with x hx using Or.inl hx.ne
    · filter_upwards [ae_lt_top' hB h] with x hx using Or.inr hx.ne
  have key : ∫⁻ x, BertsekasShreve.BorelFinite.posPart (fun x => (A x : EReal) - B x) x ∂ν + ∫⁻ x, B x ∂ν =
      ∫⁻ x, BertsekasShreve.BorelFinite.negPart (fun x => (A x : EReal) - B x) x ∂ν + ∫⁻ x, A x ∂ν := by
    rw [← lintegral_add_right' _ hB, ← lintegral_add_right' _ hA]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    exact sub_parts (A x) (B x) hx
  have h1 : ∫⁻ x, BertsekasShreve.BorelFinite.posPart (fun x => (A x : EReal) - B x) x ∂ν ≤ ∫⁻ x, A x ∂ν := by
    refine lintegral_mono fun x => ?_
    exact pos_sub_le (A x) (B x)
  have h2 : ∫⁻ x, BertsekasShreve.BorelFinite.negPart (fun x => (A x : EReal) - B x) x ∂ν ≤ ∫⁻ x, B x ∂ν := by
    refine lintegral_mono fun x => ?_
    exact neg_sub_le (A x) (B x)
  unfold extInt
  exact final_arith key h2 h1 hfin

lemma esub_ne_top {P : ℝ≥0∞} (hP : P ≠ ⊤) (Q : ℝ≥0∞) : (P : EReal) - Q ≠ ⊤ := by
  rcases eq_or_ne Q ⊤ with rfl | hQ
  · lift P to NNReal using hP; simp
  · rw [esub_fin hP hQ]; exact EReal.coe_ne_top _

lemma top_esub {B : ℝ≥0∞} (hB : B ≠ ⊤) : (⊤ : EReal) - (B : EReal) = ⊤ := by
  lift B to NNReal using hB; simp

lemma badd_decomp (a : EReal) (P Q : ℝ≥0∞)
    (h : ((-a).toENNReal ≠ ⊤ ∧ Q ≠ ⊤) ∨ (a.toENNReal ≠ ⊤ ∧ P ≠ ⊤)) :
    badd a ((P : EReal) - Q) =
      ((a.toENNReal + P : ℝ≥0∞) : EReal) - (((-a).toENNReal + Q : ℝ≥0∞) : EReal) := by
  induction a using EReal.rec with
  | bot =>
    have hP : P ≠ ⊤ := by simpa using h
    simp [badd, esub_ne_top hP]
  | top =>
    have hQ : Q ≠ ⊤ := by simpa using h
    lift Q to NNReal using hQ
    simp [badd]
  | coe r =>
    rw [← EReal.coe_neg, tE, tE]
    rcases eq_or_ne P ⊤ with rfl | hP
    · have hQ : Q ≠ ⊤ := by simpa using h
      simp only [add_top, EReal.coe_ennreal_top]
      rw [top_esub hQ, top_esub (B := ENNReal.ofReal (-r) + Q) (by simp [hQ])]
      simp [badd]
    rcases eq_or_ne Q ⊤ with rfl | hQ
    · lift P to NNReal using hP
      simp [badd]
    · have h1 : ((P : EReal) - Q) ≠ ⊤ := by rw [esub_fin hP hQ]; exact EReal.coe_ne_top _
      have h2 : (r : EReal) ≠ ⊤ := EReal.coe_ne_top _
      simp only [badd, h1, h2, or_self, if_false]
      rw [esub_fin hP hQ, esub_fin (by simp [hP]) (by simp [hQ]), ← EReal.coe_add,
        EReal.coe_eq_coe_iff, ENNReal.toReal_add (by simp) hP, ENNReal.toReal_add (by simp) hQ,
        ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
      rcases le_total r 0 with hr | hr
      · rw [max_eq_right hr, max_eq_left (by linarith)]; ring
      · rw [max_eq_left hr, max_eq_right (by linarith)]; ring


lemma extInt_congr_ae {X : Type*} [MeasurableSpace X] (ν : Measure X) {f g : X → EReal}
    (h : f =ᵐ[ν] g) : extInt (fun φ => ∫⁻ x, φ x ∂ν) f = extInt (fun φ => ∫⁻ x, φ x ∂ν) g := by
  have h1 : ∫⁻ x, BertsekasShreve.BorelFinite.posPart f x ∂ν =
      ∫⁻ x, BertsekasShreve.BorelFinite.posPart g x ∂ν :=
    lintegral_congr_ae (h.mono fun x hx => by simp [BertsekasShreve.BorelFinite.posPart, hx])
  have h2 : ∫⁻ x, BertsekasShreve.BorelFinite.negPart f x ∂ν =
      ∫⁻ x, BertsekasShreve.BorelFinite.negPart g x ∂ν :=
    lintegral_congr_ae (h.mono fun x hx => by simp [BertsekasShreve.BorelFinite.negPart, hx])
  unfold extInt; beta_reduce; rw [h1, h2]

/-! ## Part 7: the conditional cost as a difference of nonnegative conditional integrals -/

lemma integrand_umeas (M : Model S C W) [MeasurableSpace.CountablyGenerated S]
    [MeasurableSpace.CountablyGenerated C] (π : Policy M) (a : ℕ → S × C → ℝ≥0∞)
    (ha : ∀ n, UMeasurable (a n)) (j n : ℕ) :
    UMeasurable (fun z : Hist S C n × C => a n (z.1.2, z.2) + ∫⁻ y, condInt M π a j (n + 1)
      ((Fin.snoc (α := fun _ => S × C) z.1.1 (z.1.2, z.2), y) : Hist S C (n + 1))
        ∂(M.t (z.1.2, z.2))) := by
  have hT : Measurable (fun z : Hist S C n × C => M.t (z.1.2, z.2)) :=
    (t_meas M).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hI := prop7_46_umeasurable_lintegral
    (umkOf (fun z : Hist S C n × C => M.t (z.1.2, z.2)) hT (fun _ => inferInstance))
    (fun w : (Hist S C n × C) × S => condInt M π a j (n + 1)
      ((Fin.snoc (α := fun _ => S × C) w.1.1.1 (w.1.1.2, w.1.2), w.2) : Hist S C (n + 1)))
    (umeas_comp (condInt_umeas M π a ha j (n + 1)) (hist_snoc_meas n))
  have hA : UMeasurable (fun z : Hist S C n × C => a n (z.1.2, z.2)) :=
    umeas_comp (ha n) ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact umeas_add hA hI

/-- Stage costs `α^k g` and their positive and negative parts. -/
noncomputable def cst (M : Model S C W) (k : ℕ) (z : S × C) : EReal :=
  ((M.α ^ k : ℝ) : EReal) * M.g z

noncomputable def apos (M : Model S C W) (k : ℕ) (z : S × C) : ℝ≥0∞ := (cst M k z).toENNReal

noncomputable def aneg (M : Model S C W) (k : ℕ) (z : S × C) : ℝ≥0∞ := (-(cst M k z)).toENNReal

open Classical in
/-- The cost modified to vanish off `Γ`. -/
noncomputable def gt (M : Model S C W) (z : S × C) : EReal := if z ∈ M.Γ then M.g z else 0

noncomputable def apos' (M : Model S C W) (k : ℕ) (z : S × C) : ℝ≥0∞ :=
  (((M.α ^ k : ℝ) : EReal) * gt M z).toENNReal

noncomputable def aneg' (M : Model S C W) (k : ℕ) (z : S × C) : ℝ≥0∞ :=
  (-(((M.α ^ k : ℝ) : EReal) * gt M z)).toENNReal

lemma apos_eq (M : Model S C W) (k : ℕ) (z : S × C) (hz : z ∈ M.Γ) : apos M k z = apos' M k z := by
  simp [apos, apos', cst, gt, hz]

lemma aneg_eq (M : Model S C W) (k : ℕ) (z : S × C) (hz : z ∈ M.Γ) : aneg M k z = aneg' M k z := by
  simp [aneg, aneg', cst, gt, hz]

lemma gt_umeas (M : Model S C W) [T2Space (S × C)] [OpensMeasurableSpace (S × C)] :
    UMeasurable (gt M) := by
  apply umeas_of_lt
  intro c p hp
  have e : {u | gt M u < (c : EReal)} =
      {z | z ∈ {z : S × C | z.2 ∈ M.U z.1} ∧ M.g z < (c : EReal)} ∪
        ({z : S × C | z.2 ∈ M.U z.1}ᶜ ∩ {_z | (0 : EReal) < c}) := by
    ext z
    by_cases hz : z ∈ M.Γ
    · have hz' : z.2 ∈ M.U z.1 := hz
      simp [gt, hz, hz']
    · have hz' : z.2 ∉ M.U z.1 := hz
      simp [gt, hz, hz']
  rw [e]
  refine (bf_analytic_null p _ (M.g_lsa.2 c)).union
    ((bf_analytic_null p _ M.Γ_analytic).compl.inter ?_)
  exact (MeasurableSet.const _).nullMeasurableSet

lemma apos'_umeas (M : Model S C W) [T2Space (S × C)] [OpensMeasurableSpace (S × C)] (k : ℕ) :
    UMeasurable (apos' M k) := by
  have e : apos' M k = (fun e : EReal => ENNReal.ofReal (M.α ^ k) * e.toENNReal) ∘ gt M := by
    funext z; simp only [apos', Function.comp]
    exact toENNReal_coe_mul_pos (pow_pos M.α_pos k) _
  rw [e]
  exact umeas_comp' (gt_umeas M) (measurable_const.mul EReal.continuous_toENNReal.measurable)

lemma aneg'_umeas (M : Model S C W) [T2Space (S × C)] [OpensMeasurableSpace (S × C)] (k : ℕ) :
    UMeasurable (aneg' M k) := by
  have e : aneg' M k = (fun e : EReal => ENNReal.ofReal (M.α ^ k) * (-e).toENNReal) ∘ gt M := by
    funext z; simp only [aneg', Function.comp]
    exact toENNReal_neg_coe_mul_pos (pow_pos M.α_pos k) _
  rw [e]
  exact umeas_comp' (gt_umeas M) (measurable_const.mul
    (EReal.continuous_toENNReal.comp continuous_neg).measurable)

lemma condCost_succ (M : Model S C W) (π : Policy M) (j n : ℕ) (h : Hist S C n) :
    condCost M π (j + 1) n h = extInt (fun φ => ∫⁻ u, φ u ∂(π.kernel n h))
      (fun u => badd (cst M n (h.2, u))
        (extInt (fun φ => ∫⁻ y, φ y ∂(M.t (h.2, u)))
          (fun y => condCost M π j (n + 1)
            ((Fin.snoc (α := fun _ => S × C) h.1 (h.2, u), y) : Hist S C (n + 1))))) := rfl

lemma condCost_eq (M : Model S C W) [T2Space S] [T2Space C] [OpensMeasurableSpace C]
    [T2Space (S × C)] [OpensMeasurableSpace (S × C)]
    [MeasurableSpace.CountablyGenerated S] [MeasurableSpace.CountablyGenerated C]
    (π : Policy M) : ∀ j n (h : Hist S C n),
      (condInt M π (apos M) j n h ≠ ⊤ ∨ condInt M π (aneg M) j n h ≠ ⊤) →
      condCost M π j n h = (condInt M π (apos M) j n h : EReal) - condInt M π (aneg M) j n h
  | 0, n, h, _ => by simp [condCost, condInt]
  | j + 1, n, h, hfin => by
    by_cases hn : n < M.N
    swap
    · have hk : π.kernel n h = 0 := by simp [Policy.kernel, dif_neg hn]
      rw [condCost_succ, condInt_succ, condInt_succ, hk]
      simp [extInt]
    haveI := kernel_prob M π hn h
    -- the pieces
    set h' : C → Fin (n + 1) → S × C := fun u => Fin.snoc (α := fun _ => S × C) h.1 (h.2, u)
      with hh'
    set P' : C → ℝ≥0∞ := fun u => ∫⁻ y, condInt M π (apos M) j (n + 1)
      ((h' u, y) : Hist S C (n + 1)) ∂(M.t (h.2, u)) with hP'
    set Q' : C → ℝ≥0∞ := fun u => ∫⁻ y, condInt M π (aneg M) j (n + 1)
      ((h' u, y) : Hist S C (n + 1)) ∂(M.t (h.2, u)) with hQ'
    have hPA : condInt M π (apos M) (j + 1) n h = ∫⁻ u, (apos M n (h.2, u) + P' u)
        ∂(π.kernel n h) := rfl
    have hQB : condInt M π (aneg M) (j + 1) n h = ∫⁻ u, (aneg M n (h.2, u) + Q' u)
        ∂(π.kernel n h) := rfl
    -- measurability
    have cpos : ∀ k (h'' : Hist S C k), condInt M π (apos M) j k h'' =
        condInt M π (apos' M) j k h'' :=
      fun k h'' => condInt_congr M π _ _ (fun m z hz => apos_eq M m z hz) j k h''
    have cneg : ∀ k (h'' : Hist S C k), condInt M π (aneg M) j k h'' =
        condInt M π (aneg' M) j k h'' :=
      fun k h'' => condInt_congr M π _ _ (fun m z hz => aneg_eq M m z hz) j k h''
    have hPy : ∀ u, AEMeasurable (fun y => condInt M π (apos M) j (n + 1)
        ((h' u, y) : Hist S C (n + 1))) (M.t (h.2, u)) := by
      intro u
      have e : (fun y => condInt M π (apos M) j (n + 1) ((h' u, y) : Hist S C (n + 1))) =
          (fun y => condInt M π (apos' M) j (n + 1) ((h' u, y) : Hist S C (n + 1))) :=
        funext fun y => cpos _ _
      rw [e]
      exact umeas_aem (umeas_comp (condInt_umeas M π _ (apos'_umeas M) j (n + 1))
        measurable_prodMk_left) _
    have hQy : ∀ u, AEMeasurable (fun y => condInt M π (aneg M) j (n + 1)
        ((h' u, y) : Hist S C (n + 1))) (M.t (h.2, u)) := by
      intro u
      have e : (fun y => condInt M π (aneg M) j (n + 1) ((h' u, y) : Hist S C (n + 1))) =
          (fun y => condInt M π (aneg' M) j (n + 1) ((h' u, y) : Hist S C (n + 1))) :=
        funext fun y => cneg _ _
      rw [e]
      exact umeas_aem (umeas_comp (condInt_umeas M π _ (aneg'_umeas M) j (n + 1))
        measurable_prodMk_left) _
    have hmu : Measurable (fun u : C => ((h, u) : Hist S C n × C)) := measurable_prodMk_left
    have hAm : AEMeasurable (fun u => apos M n (h.2, u) + P' u) (π.kernel n h) := by
      refine (umeas_aem (umeas_comp (integrand_umeas M π (apos' M) (apos'_umeas M) j n) hmu)
        _).congr ?_
      filter_upwards [kernel_ae_U M π hn h] with u hu
      simp only [Function.comp, hP', hh']
      rw [apos_eq M n (h.2, u) hu]
      congr 1
      exact lintegral_congr fun y => (cpos _ _).symm
    have hBm : AEMeasurable (fun u => aneg M n (h.2, u) + Q' u) (π.kernel n h) := by
      refine (umeas_aem (umeas_comp (integrand_umeas M π (aneg' M) (aneg'_umeas M) j n) hmu)
        _).congr ?_
      filter_upwards [kernel_ae_U M π hn h] with u hu
      simp only [Function.comp, hQ', hh']
      rw [aneg_eq M n (h.2, u) hu]
      congr 1
      exact lintegral_congr fun y => (cneg _ _).symm
    -- the integrand, almost everywhere
    have hpt : ∀ᵐ u ∂(π.kernel n h), badd (cst M n (h.2, u))
        (extInt (fun φ => ∫⁻ y, φ y ∂(M.t (h.2, u)))
          (fun y => condCost M π j (n + 1) ((h' u, y) : Hist S C (n + 1)))) =
        ((apos M n (h.2, u) + P' u : ℝ≥0∞) : EReal) - ((aneg M n (h.2, u) + Q' u : ℝ≥0∞)) := by
      rcases hfin with hfin | hfin
      · rw [hPA] at hfin
        filter_upwards [ae_lt_top' hAm hfin] with u hu
        have hu1 : apos M n (h.2, u) ≠ ⊤ := fun h0 => by simp [h0] at hu
        have hu2 : P' u ≠ ⊤ := fun h0 => by simp [h0] at hu
        have hy : ∀ᵐ y ∂(M.t (h.2, u)),
            condInt M π (apos M) j (n + 1) ((h' u, y) : Hist S C (n + 1)) ≠ ⊤ :=
          (ae_lt_top' (hPy u) hu2).mono fun _ hy => hy.ne
        rw [extInt_congr_ae _ (hy.mono fun y hy => condCost_eq M π j (n + 1) _ (Or.inl hy)),
          extInt_sub _ (hPy u) (hQy u) (Or.inl hu2)]
        exact badd_decomp _ _ _ (Or.inr ⟨hu1, hu2⟩)
      · rw [hQB] at hfin
        filter_upwards [ae_lt_top' hBm hfin] with u hu
        have hu1 : aneg M n (h.2, u) ≠ ⊤ := fun h0 => by simp [h0] at hu
        have hu2 : Q' u ≠ ⊤ := fun h0 => by simp [h0] at hu
        have hy : ∀ᵐ y ∂(M.t (h.2, u)),
            condInt M π (aneg M) j (n + 1) ((h' u, y) : Hist S C (n + 1)) ≠ ⊤ :=
          (ae_lt_top' (hQy u) hu2).mono fun _ hy => hy.ne
        rw [extInt_congr_ae _ (hy.mono fun y hy => condCost_eq M π j (n + 1) _ (Or.inr hy)),
          extInt_sub _ (hPy u) (hQy u) (Or.inr hu2)]
        exact badd_decomp _ _ _ (Or.inl ⟨hu1, hu2⟩)
    rw [condCost_succ, extInt_congr_ae _ hpt, extInt_sub _ hAm hBm
      (by rw [← hPA, ← hQB]; exact hfin), hPA, hQB]


/-! ## Part 8: the stage sum and the assembly -/

lemma real_parts (x y : ℝ) :
    ENNReal.ofReal (x + y) + (ENNReal.ofReal (-x) + ENNReal.ofReal (-y)) =
      ENNReal.ofReal (-(x + y)) + (ENNReal.ofReal x + ENNReal.ofReal y) := by
  have key : ∀ t : ℝ, max t 0 = t + max (-t) 0 := by
    intro t; rcases le_total t 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hm : ∀ t : ℝ, ENNReal.ofReal t = ENNReal.ofReal (max t 0) := fun t => by
    rcases le_total t 0 with h | h
    · rw [ENNReal.ofReal_of_nonpos h, max_eq_right h, ENNReal.ofReal_zero]
    · rw [max_eq_left h]
  rw [hm (x + y), hm (-x), hm (-y), hm (-(x + y)), hm x, hm y,
    ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
    ← ENNReal.ofReal_add (le_max_right _ _) (by positivity),
    ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
    ← ENNReal.ofReal_add (le_max_right _ _) (by positivity)]
  congr 1
  linarith [key x, key y, key (x + y)]

lemma bsum_cons (a : EReal) (l : List EReal) : bsum (a :: l) = badd a (bsum l) := rfl

lemma bsum_parts : ∀ l : List EReal,
    (bsum l).toENNReal + (l.map fun e => (-e).toENNReal).sum =
      (-(bsum l)).toENNReal + (l.map fun e => e.toENNReal).sum ∧
    (bsum l).toENNReal ≤ (l.map fun e => e.toENNReal).sum ∧
    (-(bsum l)).toENNReal ≤ (l.map fun e => (-e).toENNReal).sum
  | [] => by simp [bsum]
  | a :: l => by
    obtain ⟨ih1, ih2, ih3⟩ := bsum_parts l
    simp only [List.map_cons, List.sum_cons, bsum_cons]
    generalize bsum l = b at ih1 ih2 ih3 ⊢
    generalize (l.map fun e => e.toENNReal).sum = P at ih1 ih2 ih3 ⊢
    generalize (l.map fun e => (-e).toENNReal).sum = Q at ih1 ih2 ih3 ⊢
    by_cases htop : a = ⊤ ∨ b = ⊤
    · have e : badd a b = ⊤ := by simp [badd, htop]
      rw [e]
      rcases htop with rfl | rfl
      · simp
      · have : P = ⊤ := top_le_iff.1 (by simpa using ih2)
        simp [this]
    have e : badd a b = a + b := by simp [badd, htop]
    rw [e]
    push Not at htop
    obtain ⟨ha, hbt⟩ := htop
    by_cases hbot : a = ⊥ ∨ b = ⊥
    · have e2 : a + b = ⊥ := by
        rcases hbot with rfl | rfl
        · simp
        · simp
      rw [e2]
      rcases hbot with rfl | rfl
      · simp
      · have : Q = ⊤ := top_le_iff.1 (by simpa using ih3)
        simp [this]
    push Not at hbot
    obtain ⟨hab, hbb⟩ := hbot
    lift a to ℝ using ⟨ha, hab⟩
    lift b to ℝ using ⟨hbt, hbb⟩
    rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_neg]
    simp only [tE]
    rw [← EReal.coe_neg] at ih1 ih3
    simp only [tE] at ih1 ih2 ih3
    refine ⟨?_, ?_, ?_⟩
    · have hbp : ENNReal.ofReal b ≠ ⊤ := ENNReal.ofReal_ne_top
      apply (ENNReal.add_left_inj hbp).1
      calc ENNReal.ofReal (a + b) + (ENNReal.ofReal (-a) + Q) + ENNReal.ofReal b
          = ENNReal.ofReal (a + b) + ENNReal.ofReal (-a) + (ENNReal.ofReal b + Q) := by ring
        _ = ENNReal.ofReal (a + b) + ENNReal.ofReal (-a) + (ENNReal.ofReal (-b) + P) := by
          rw [ih1]
        _ = (ENNReal.ofReal (a + b) + (ENNReal.ofReal (-a) + ENNReal.ofReal (-b))) + P := by ring
        _ = (ENNReal.ofReal (-(a + b)) + (ENNReal.ofReal a + ENNReal.ofReal b)) + P := by
          rw [real_parts]
        _ = ENNReal.ofReal (-(a + b)) + (ENNReal.ofReal a + P) + ENNReal.ofReal b := by ring
    · calc ENNReal.ofReal (a + b) ≤ ENNReal.ofReal a + ENNReal.ofReal b :=
            ENNReal.ofReal_add_le
        _ ≤ ENNReal.ofReal a + P := add_le_add le_rfl ih2
    · calc ENNReal.ofReal (-(a + b)) ≤ ENNReal.ofReal (-a) + ENNReal.ofReal (-b) := by
            rw [neg_add]; exact ENNReal.ofReal_add_le
        _ ≤ ENNReal.ofReal (-a) + Q := add_le_add le_rfl ih3


lemma umeas_fsum {X : Type*} [MeasurableSpace X] {ι : Type*} (s : Finset ι) (f : ι → X → ℝ≥0∞)
    (hf : ∀ i ∈ s, UMeasurable (f i)) : UMeasurable (fun x => ∑ i ∈ s, f i x) := by
  letI : MeasurableSpace X := universalSigma X
  exact Finset.measurable_sum s hf

/-- The stage sum with an arbitrary one-stage cost `G`. -/
noncomputable def stG (M : Model S C W) (G : S × C → EReal) (K : ℕ) (ω : Fin M.N → S × C) :
    EReal :=
  bsum ((List.finRange M.N).map fun k : Fin M.N =>
    if (k : ℕ) < K then ((M.α ^ (k : ℕ) : ℝ) : EReal) * G (ω k) else 0)

noncomputable def PsG (M : Model S C W) (G : S × C → EReal) (K : ℕ) (ω : Fin M.N → S × C) :
    ℝ≥0∞ :=
  ∑ k : Fin M.N, if (k : ℕ) < K then (((M.α ^ (k : ℕ) : ℝ) : EReal) * G (ω k)).toENNReal else 0

noncomputable def QsG (M : Model S C W) (G : S × C → EReal) (K : ℕ) (ω : Fin M.N → S × C) :
    ℝ≥0∞ :=
  ∑ k : Fin M.N, if (k : ℕ) < K then (-(((M.α ^ (k : ℕ) : ℝ) : EReal) * G (ω k))).toENNReal
    else 0

lemma stG_parts (M : Model S C W) (G : S × C → EReal) (K : ℕ) (ω : Fin M.N → S × C) :
    (stG M G K ω).toENNReal + QsG M G K ω = (-(stG M G K ω)).toENNReal + PsG M G K ω ∧
    (stG M G K ω).toENNReal ≤ PsG M G K ω ∧ (-(stG M G K ω)).toENNReal ≤ QsG M G K ω := by
  have h := bsum_parts ((List.finRange M.N).map fun k : Fin M.N =>
    if (k : ℕ) < K then ((M.α ^ (k : ℕ) : ℝ) : EReal) * G (ω k) else 0)
  simp only [List.map_map] at h
  have eP : PsG M G K ω = ((List.finRange M.N).map ((fun e : EReal => e.toENNReal) ∘
      fun k : Fin M.N => if (k : ℕ) < K then ((M.α ^ (k : ℕ) : ℝ) : EReal) * G (ω k) else 0)).sum := by
    rw [PsG, Fin.sum_univ_def]; congr 1; apply List.map_congr_left; intro k _
    simp only [Function.comp]; split_ifs <;> simp
  have eQ : QsG M G K ω = ((List.finRange M.N).map ((fun e : EReal => (-e).toENNReal) ∘
      fun k : Fin M.N => if (k : ℕ) < K then ((M.α ^ (k : ℕ) : ℝ) : EReal) * G (ω k) else 0)).sum := by
    rw [QsG, Fin.sum_univ_def]; congr 1; apply List.map_congr_left; intro k _
    simp only [Function.comp]; split_ifs <;> simp
  rw [eP, eQ]; exact h

lemma stG_feas (M : Model S C W) (G G' : S × C → EReal) (hG : ∀ z ∈ M.Γ, G z = G' z) (K : ℕ)
    (ω : Fin M.N → S × C) (hω : Feas M ω) :
    stG M G K ω = stG M G' K ω ∧ PsG M G K ω = PsG M G' K ω ∧ QsG M G K ω = QsG M G' K ω := by
  have h : ∀ k, G (ω k) = G' (ω k) := fun k => hG _ (hω k)
  simp only [stG, PsG, QsG, h]; exact ⟨trivial, trivial, trivial⟩

lemma PsG_umeas (M : Model S C W) [T2Space (S × C)] [OpensMeasurableSpace (S × C)] (K : ℕ) :
    UMeasurable (PsG M (gt M) K) := by
  refine umeas_fsum _ _ fun k _ => ?_
  by_cases hk : (k : ℕ) < K
  · simp only [if_pos hk]
    exact umeas_comp (apos'_umeas M k) (measurable_pi_apply k)
  · simp only [if_neg hk]; exact umeas_of_meas measurable_const

lemma QsG_umeas (M : Model S C W) [T2Space (S × C)] [OpensMeasurableSpace (S × C)] (K : ℕ) :
    UMeasurable (QsG M (gt M) K) := by
  refine umeas_fsum _ _ fun k _ => ?_
  by_cases hk : (k : ℕ) < K
  · simp only [if_pos hk]
    exact umeas_comp (aneg'_umeas M k) (measurable_pi_apply k)
  · simp only [if_neg hk]; exact umeas_of_meas measurable_const

lemma gt_eq (M : Model S C W) : ∀ z ∈ M.Γ, M.g z = gt M z := fun z hz => by simp [gt, hz]

lemma stage_sum_lt (M : Model S C W) [T2Space S] [T2Space C] [OpensMeasurableSpace C]
    [T2Space (S × C)] [OpensMeasurableSpace (S × C)]
    [MeasurableSpace.CountablyGenerated S] [MeasurableSpace.CountablyGenerated C]
    (π : Policy M) (p : Measure S) [IsProbabilityMeasure p] (φ : EReal → ℝ≥0∞)
    (hφ : Measurable φ)
    (hfin : ∀ k : Fin M.N, pathInt M π p M.N (fun ω => φ (M.g (ω k))) < ⊤) :
    pathInt M π p M.N (fun ω => ∑ k : Fin M.N, ENNReal.ofReal (M.α ^ (k : ℕ)) * φ (M.g (ω k)))
      < ⊤ := by
  have e1 : pathInt M π p M.N (fun ω => ∑ k : Fin M.N, ENNReal.ofReal (M.α ^ (k : ℕ)) *
      φ (M.g (ω k))) = pathInt M π p M.N (fun ω => ∑ k : Fin M.N,
        ENNReal.ofReal (M.α ^ (k : ℕ)) * φ (gt M (ω k))) :=
    pathInt_congr_feas M π p M.N le_rfl _ _ fun ω hω =>
      Finset.sum_congr rfl fun k _ => by rw [gt_eq M _ (hω k)]
  have hum : ∀ k : Fin M.N, UMeasurable (fun ω : Fin M.N → S × C => φ (gt M (ω k))) :=
    fun k => umeas_comp' (umeas_comp (gt_umeas M) (measurable_pi_apply k)) hφ
  have hum2 : ∀ k ∈ (Finset.univ : Finset (Fin M.N)), UMeasurable
      (fun ω : Fin M.N → S × C => ENNReal.ofReal (M.α ^ (k : ℕ)) * φ (gt M (ω k))) :=
    fun k _ => umeas_comp' (hum k) (measurable_const.mul measurable_id)
  rw [e1, pathInt_sum M π p le_rfl Finset.univ _ hum2]
  refine ENNReal.sum_lt_top.2 fun k _ => ?_
  rw [pathInt_const_mul M π p _ ENNReal.ofReal_ne_top]
  have e2 : pathInt M π p M.N (fun ω => φ (gt M (ω k))) =
      pathInt M π p M.N (fun ω => φ (M.g (ω k))) :=
    pathInt_congr_feas M π p M.N le_rfl _ _ fun ω hω => by rw [gt_eq M _ (hω k)]
  rw [e2]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin k)

end BertsekasShreve.BorelFinite.JC

open BertsekasShreve.BorelFinite BertsekasShreve.BorelFinite.JC MeasureTheory ENNReal in
theorem solution {S C W : Type*}
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [BertsekasShreve.AnalyticSelection.IsBorelSpace S] [Nonempty S]
    [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C] [BertsekasShreve.AnalyticSelection.IsBorelSpace C] [Nonempty C]
    [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W] [BertsekasShreve.AnalyticSelection.IsBorelSpace W] [Nonempty W]
    (M : Model S C W)
    (hF : FPlus M ∨ FMinus M) (π : Policy M) (K : ℕ) (hKN : K ≤ M.N) (x : S) :
    J M K π x = condCost M π K 0 ((Fin.elim0, x) : Hist S C 0) := by
  haveI : T2Space S := bf_t2
  haveI : T2Space C := bf_t2
  haveI : SecondCountableTopology S := bf_scnd
  haveI : SecondCountableTopology C := bf_scnd
  set p : Measure S := Measure.dirac x with hp
  have hgt := gt_eq M
  -- the nonnegative path integrals
  have hIp : pathInt M π p M.N (PsG M M.g K) = condInt M π (apos M) K 0 ((Fin.elim0, x) : Hist S C 0) :=
    forward_identity M π x (apos M) K hKN
  have hIq : pathInt M π p M.N (QsG M M.g K) = condInt M π (aneg M) K 0 ((Fin.elim0, x) : Hist S C 0) :=
    forward_identity M π x (aneg M) K hKN
  -- replace `g` by `gt` along feasible paths
  have c1 : pathInt M π p M.N (fun ω => (stageSum M K ω).toENNReal) =
      pathInt M π p M.N (fun ω => (stG M (gt M) K ω).toENNReal) :=
    pathInt_congr_feas M π p M.N le_rfl _ _ fun ω hω => by
      rw [show stageSum M K ω = stG M M.g K ω from rfl, (stG_feas M _ _ hgt K ω hω).1]
  have c2 : pathInt M π p M.N (fun ω => (-(stageSum M K ω)).toENNReal) =
      pathInt M π p M.N (fun ω => (-(stG M (gt M) K ω)).toENNReal) :=
    pathInt_congr_feas M π p M.N le_rfl _ _ fun ω hω => by
      rw [show stageSum M K ω = stG M M.g K ω from rfl, (stG_feas M _ _ hgt K ω hω).1]
  have c3 : pathInt M π p M.N (PsG M M.g K) = pathInt M π p M.N (PsG M (gt M) K) :=
    pathInt_congr_feas M π p M.N le_rfl _ _ fun ω hω => (stG_feas M _ _ hgt K ω hω).2.1
  have c4 : pathInt M π p M.N (QsG M M.g K) = pathInt M π p M.N (QsG M (gt M) K) :=
    pathInt_congr_feas M π p M.N le_rfl _ _ fun ω hω => (stG_feas M _ _ hgt K ω hω).2.2
  have hid : pathInt M π p M.N (fun ω => (stageSum M K ω).toENNReal) +
      pathInt M π p M.N (QsG M M.g K) =
      pathInt M π p M.N (fun ω => (-(stageSum M K ω)).toENNReal) +
        pathInt M π p M.N (PsG M M.g K) := by
    rw [c1, c2, c3, c4, add_comm, ← pathInt_add M π p M.N le_rfl _ _ (QsG_umeas M K),
      add_comm _ (pathInt M π p M.N (PsG M (gt M) K)),
      ← pathInt_add M π p M.N le_rfl _ _ (PsG_umeas M K)]
    congr 1; funext ω
    rw [add_comm, (stG_parts M (gt M) K ω).1, add_comm]
  have hle1 : pathInt M π p M.N (fun ω => (-(stageSum M K ω)).toENNReal) ≤
      pathInt M π p M.N (QsG M M.g K) :=
    pathInt_mono M π p M.N _ _ fun ω => (stG_parts M M.g K ω).2.2
  have hle2 : pathInt M π p M.N (fun ω => (stageSum M K ω).toENNReal) ≤
      pathInt M π p M.N (PsG M M.g K) :=
    pathInt_mono M π p M.N _ _ fun ω => (stG_parts M M.g K ω).2.1
  -- finiteness from (F⁺) / (F⁻)
  have hfin : pathInt M π p M.N (PsG M M.g K) ≠ ⊤ ∨ pathInt M π p M.N (QsG M M.g K) ≠ ⊤ := by
    rcases hF with hF | hF
    · right
      refine (lt_of_le_of_lt (pathInt_mono M π p M.N _ _ fun ω => ?_)
        (stage_sum_lt M π p (fun e => (-e).toENNReal)
          (EReal.continuous_toENNReal.comp continuous_neg).measurable (fun k => hF π x k))).ne
      refine Finset.sum_le_sum fun k _ => ?_
      split_ifs
      · rw [toENNReal_neg_coe_mul_pos (pow_pos M.α_pos _)]
      · exact zero_le
    · left
      refine (lt_of_le_of_lt (pathInt_mono M π p M.N _ _ fun ω => ?_)
        (stage_sum_lt M π p (fun e => e.toENNReal)
          EReal.continuous_toENNReal.measurable (fun k => hF π x k))).ne
      refine Finset.sum_le_sum fun k _ => ?_
      split_ifs
      · rw [toENNReal_coe_mul_pos (pow_pos M.α_pos _)]
      · exact zero_le
  have hJ : J M K π x = (pathInt M π p M.N (PsG M M.g K) : EReal) -
      pathInt M π p M.N (QsG M M.g K) := by
    show extInt (pathInt M π p M.N) (stageSum M K) = _
    unfold extInt
    exact final_arith hid hle1 hle2 hfin
  rw [hJ, hIp, hIq]
  exact (condCost_eq M π K 0 _ (by rw [← hIp, ← hIq]; exact hfin)).symm
