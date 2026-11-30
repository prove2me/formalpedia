-- Prove2me | solution 1 for BertsekasShreve.BorelFinite.H_lowerSemianalytic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T07:47:38.825865+00:00
-- url     : https://prove2.me/submissions/b94d284e-28b4-4769-92fb-ffb29084477c

import Mathlib
import Definitions.hex_02.hex_1c.Def_BertsekasShreve_BorelFinite_Model
import Definitions.hex_4c.hex_ad.Def_BertsekasShreve_BorelFinite_Policy
import Definitions.hex_e6.hex_f5.Def_BertsekasShreve_BorelFinite_Operators
import Theorems.hex_75.hex_f4.Thm_lintegral_lowerSemianalytic

namespace BertsekasShreve.BorelFinite.HLsa

open MeasureTheory Set Filter Topology ENNReal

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

lemma bf_nullMeasurable_of_lt {X : Type*} [MeasurableSpace X] (ν : Measure X) (f : X → EReal)
    (h : ∀ c : ℝ, NullMeasurableSet {u | f u < (c : EReal)} ν) : NullMeasurable f ν := by
  have key : ∀ c : EReal, NullMeasurableSet (f ⁻¹' Iio c) ν := by
    intro c
    induction c using EReal.rec with
    | bot => simp only [Iio_bot, preimage_empty]; exact nullMeasurableSet_empty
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
      rw [this]; exact NullMeasurableSet.iUnion (fun n => h n)
    | coe c => exact h c
  exact measurable_of_Iio (f := (f : NullMeasurableSpace X ν → EReal)) key


lemma bf_neg_ae {X : Type*} [MeasurableSpace X] {ν : Measure X} {f : X → EReal}
    (hf : AEMeasurable f ν) : AEMeasurable (negPart f) ν :=
  (EReal.continuous_toENNReal.comp continuous_neg).measurable.comp_aemeasurable hf

lemma hl_inter {α : Type*} [TopologicalSpace α] [T2Space α] {A B : Set α}
    (hA : AnalyticSet A) (hB : AnalyticSet B) : AnalyticSet (A ∩ B) := by
  rw [Set.inter_eq_iInter]
  exact AnalyticSet.iInter (fun b => by cases b <;> assumption)

lemma hl_preimage_of_subset_range {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {j : X → Z} (hj : IsEmbedding j) {A : Set Z} (hA : AnalyticSet A) (hAr : A ⊆ range j) :
    AnalyticSet (j ⁻¹' A) := by
  rw [AnalyticSet] at hA
  rcases hA with hA | ⟨φ, hφ, rfl⟩
  · subst hA; simp [analyticSet_empty]
  · let ψ : (ℕ → ℕ) → range j := fun σ => ⟨φ σ, hAr ⟨σ, rfl⟩⟩
    have hψ : Continuous ψ := hφ.subtype_mk _
    rw [AnalyticSet]
    right
    refine ⟨hj.toHomeomorph.symm ∘ ψ, hj.toHomeomorph.symm.continuous.comp hψ, ?_⟩
    ext x
    simp only [mem_range, mem_preimage, Function.comp_apply]
    constructor
    · rintro ⟨σ, hσ⟩
      refine ⟨σ, ?_⟩
      rw [← hσ]
      have := hj.toHomeomorph_apply_coe (hj.toHomeomorph.symm (ψ σ))
      rw [Homeomorph.apply_symm_apply] at this
      exact this
    · rintro ⟨σ, hσ⟩
      refine ⟨σ, ?_⟩
      have : ψ σ = hj.toHomeomorph x := Subtype.ext (by simp [ψ, hσ])
      rw [this, Homeomorph.symm_apply_apply]

lemma hl_preimage_embedding {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {j : X → Z} (hj : IsEmbedding j) (hjr : MeasurableSet (range j)) {A : Set Z}
    (hA : AnalyticSet A) : AnalyticSet (j ⁻¹' A) := by
  have : j ⁻¹' A = j ⁻¹' (A ∩ range j) := by
    ext x; simp
  rw [this]
  exact hl_preimage_of_subset_range hj (hl_inter hA hjr.analyticSet) inter_subset_right

open BertsekasShreve.AnalyticSelection in
theorem hl_step1 {S C : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    [IsBorelSpace S] [Nonempty S]
    [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C] [IsBorelSpace C] [Nonempty C]
    (T : S × C → Measure S) (hT : Measurable T) (hTp : ∀ z, IsProbabilityMeasure (T z))
    (h : S → ℝ≥0∞) (hh : ∀ c, AnalyticSet {s | h s < c}) (c : ℝ≥0∞) :
    AnalyticSet {z | ∫⁻ y, h y ∂(T z) < c} := by
  obtain ⟨ZS, mS, cS, sS, BS, hBS, ⟨eS⟩⟩ := IsBorelSpace.exists_homeomorph_borel (X := S)
  obtain ⟨ZC, mC, cC, sC, BC, hBC, ⟨eC⟩⟩ := IsBorelSpace.exists_homeomorph_borel (X := C)
  letI : MeasurableSpace ZS := borel ZS
  haveI : BorelSpace ZS := ⟨rfl⟩
  letI : MeasurableSpace ZC := borel ZC
  haveI : BorelSpace ZC := ⟨rfl⟩
  let ιS : S → ZS := fun s => (eS s : ZS)
  let ιC : C → ZC := fun s => (eC s : ZC)
  have hιS : MeasurableEmbedding ιS :=
    (MeasurableEmbedding.subtype_coe hBS).comp eS.toMeasurableEquiv.measurableEmbedding
  have hιC : MeasurableEmbedding ιC :=
    (MeasurableEmbedding.subtype_coe hBC).comp eC.toMeasurableEquiv.measurableEmbedding
  have hιSc : IsEmbedding ιS := IsEmbedding.subtypeVal.comp eS.isEmbedding
  have hιCc : IsEmbedding ιC := IsEmbedding.subtypeVal.comp eC.isEmbedding
  have hιSr : range ιS = BS := by
    ext y; constructor
    · rintro ⟨s, rfl⟩; exact (eS s).2
    · intro hy; exact ⟨eS.symm ⟨y, hy⟩, by simp [ιS]⟩
  have hιCr : range ιC = BC := by
    ext y; constructor
    · rintro ⟨s, rfl⟩; exact (eC s).2
    · intro hy; exact ⟨eC.symm ⟨y, hy⟩, by simp [ιC]⟩
  classical
  let s0 : S := Classical.arbitrary S
  let c0 : C := Classical.arbitrary C
  let rS : ZS → S := fun y => if hy : y ∈ BS then eS.symm ⟨y, hy⟩ else s0
  let rC : ZC → C := fun y => if hy : y ∈ BC then eC.symm ⟨y, hy⟩ else c0
  have hrS : Measurable rS :=
    Measurable.dite eS.symm.continuous.measurable measurable_const hBS
  have hrC : Measurable rC :=
    Measurable.dite eC.symm.continuous.measurable measurable_const hBC
  have hrSι : ∀ s, rS (ιS s) = s := by intro s; simp [rS, ιS]
  have hrCι : ∀ s, rC (ιC s) = s := by intro s; simp [rC, ιC]
  let κ : ZS × ZC → Measure ZS := fun x => (T (rS x.1, rC x.2)).map ιS
  have hκ : Measurable κ :=
    (Measure.measurable_map _ hιS.measurable).comp
      (hT.comp ((hrS.comp measurable_fst).prodMk (hrC.comp measurable_snd)))
  have hκp : ∀ x, IsProbabilityMeasure (κ x) := fun x => by
    haveI := hTp (rS x.1, rC x.2)
    exact Measure.isProbabilityMeasure_map hιS.measurable.aemeasurable
  let h' : ZS → ℝ≥0∞ := fun y => if hy : y ∈ BS then h (eS.symm ⟨y, hy⟩) else ⊤
  have hh'ι : ∀ s, h' (ιS s) = h s := by intro s; simp [h', ιS]
  let f' : (ZS × ZC) × ZS → ℝ≥0∞ := fun p => h' p.2
  have hf' : IsLowerSemianalytic f' := by
    intro c
    have : {p | f' p < c} = Prod.snd ⁻¹' (ιS '' {s | h s < c}) := by
      ext ⟨x, y⟩
      simp only [mem_setOf_eq, mem_preimage, mem_image, f']
      constructor
      · intro hlt
        by_cases hy : y ∈ BS
        · refine ⟨eS.symm ⟨y, hy⟩, by simpa [h', hy] using hlt, by simp [ιS]⟩
        · simp [h', hy] at hlt
      · rintro ⟨s, hs, rfl⟩; simpa [hh'ι] using hs
    rw [this]
    exact ((hh c).image_of_continuous hιSc.continuous).preimage continuous_snd
  have hG := lintegral_lowerSemianalytic hf' hκ hκp c
  let j : S × C → ZS × ZC := Prod.map ιS ιC
  have hj : IsEmbedding j := hιSc.prodMap hιCc
  have hjr : MeasurableSet (range j) := by
    rw [Set.range_prodMap, hιSr, hιCr]; exact hBS.prod hBC
  have heq : {z | ∫⁻ y, h y ∂(T z) < c} = j ⁻¹' {x | ∫⁻ y, f' (x, y) ∂(κ x) < c} := by
    ext z
    simp only [mem_setOf_eq, mem_preimage]
    have hk : κ (j z) = (T z).map ιS := by simp [κ, j, hrSι, hrCι]
    rw [hk, hιS.lintegral_map]
    simp [f', hh'ι]
  rw [heq]
  exact hl_preimage_embedding hj hjr hG

lemma hl_comp {X : Type*} [TopologicalSpace X] (J : X → EReal)
    (hJ : ∀ c : ℝ, AnalyticSet {x | J x < (c : EReal)}) (φ : EReal → ℝ≥0∞) (hφ : Continuous φ)
    (hm : Monotone φ) (htop : φ ⊤ = ⊤) (c : ℝ≥0∞) : AnalyticSet {x | φ (J x) < c} := by
  have : {x | φ (J x) < c} =
      ⋃ q : {q : ℚ // φ (((q : ℝ)) : EReal) < c}, {x | J x < (((q : ℚ) : ℝ) : EReal)} := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · intro hx
      have hne : J x ≠ ⊤ := by
        intro h; rw [h, htop] at hx; exact not_top_lt hx
      have hU : φ ⁻¹' Iio c ∈ 𝓝 (J x) := (isOpen_Iio.preimage hφ).mem_nhds hx
      obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds hU ⟨⊤, lt_top_iff_ne_top.2 hne⟩
      obtain ⟨q, hq1, hq2⟩ := EReal.lt_iff_exists_rat_btwn.1 hu
      exact ⟨⟨q, hsub ⟨hq1.le, hq2⟩⟩, hq1⟩
    · rintro ⟨⟨q, hq⟩, hx⟩
      exact lt_of_le_of_lt (hm hx.le) hq
  rw [this]
  exact AnalyticSet.iUnion (fun q => hJ _)

lemma hl_phi_cont (n : ℕ) : Continuous (fun e : EReal => (e + ((n : ℝ) : EReal)).toENNReal) :=
  EReal.continuous_toENNReal.comp (continuous_iff_continuousAt.2 fun e =>
    ContinuousAt.comp (g := fun p : EReal × EReal => p.1 + p.2)
      (f := fun x : EReal => (x, ((n : ℝ) : EReal))) (x := e)
      (EReal.continuousAt_add (p := (e, ((n : ℝ) : EReal))) (Or.inr (EReal.coe_ne_bot _))
      (Or.inr (EReal.coe_ne_top _))) (Continuous.continuousAt (by fun_prop)))

lemma hl_phi_mono (n : ℕ) : Monotone (fun e : EReal => (e + ((n : ℝ) : EReal)).toENNReal) :=
  fun _ _ hab => EReal.toENNReal_le_toENNReal (add_le_add_left hab _)

lemma hl_pt (e : EReal) (n : ℕ) :
    (e + ((n : ℝ) : EReal)).toENNReal + min (-e).toENNReal (n : ℝ≥0∞) = e.toENNReal + n := by
  induction e using EReal.rec with
  | bot => simp
  | top => rw [EReal.top_add_coe]; simp
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_neg, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal,
      EReal.real_coe_toENNReal]
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    rcases le_or_gt 0 r with hr | hr
    · rw [ENNReal.ofReal_of_nonpos (by linarith : -r ≤ 0), ENNReal.ofReal_add hr hn,
        ENNReal.ofReal_natCast]
      simp
    · rw [ENNReal.ofReal_of_nonpos hr.le]
      rcases le_or_gt (-(n : ℝ)) r with hr' | hr'
      · have h1 : ENNReal.ofReal (-r) ≤ (n : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (by linarith)
        rw [min_eq_left h1, ← ENNReal.ofReal_add (by linarith) (by linarith)]
        rw [show r + n + -r = (n : ℝ) by ring, ENNReal.ofReal_natCast, zero_add]
      · have h1 : (n : ℝ≥0∞) ≤ ENNReal.ofReal (-r) := by
          rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (by linarith)
        rw [min_eq_right h1, ENNReal.ofReal_of_nonpos (by linarith)]

lemma hl_int {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (J : X → EReal) (hJ : AEMeasurable J ν) (n : ℕ) :
    ∫⁻ y, (J y + ((n : ℝ) : EReal)).toENNReal ∂ν + ∫⁻ y, min (negPart J y) (n : ℝ≥0∞) ∂ν =
      ∫⁻ y, posPart J y ∂ν + n := by
  have hm : AEMeasurable (fun y => (J y + ((n : ℝ) : EReal)).toENNReal) ν :=
    (hl_phi_cont n).measurable.comp_aemeasurable hJ
  rw [← lintegral_add_left' hm]
  simp_rw [negPart, posPart, hl_pt]
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

lemma hl_sup {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (J : X → EReal) (hJ : AEMeasurable J ν) :
    ⨆ n : ℕ, ∫⁻ y, min (negPart J y) (n : ℝ≥0∞) ∂ν = ∫⁻ y, negPart J y ∂ν := by
  rw [← lintegral_iSup' (fun n => (bf_neg_ae hJ).min aemeasurable_const)
    (ae_of_all _ fun y => fun m n hmn => min_le_min_left _ (Nat.cast_le.2 hmn))]
  congr 1; funext y
  rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]

lemma hl_key (P N : ℝ≥0∞) (Q Nn : ℕ → ℝ≥0∞) (hsum : ∀ n, Q n + Nn n = P + n)
    (hNn : ∀ n, Nn n ≤ n) (hsup : ⨆ n, Nn n = N) (c : ℝ) :
    (if P = ⊤ then (⊤ : EReal) else (P : EReal) - N) < (c : EReal) ↔
      ∃ n : ℕ, Q n < ENNReal.ofReal (c + n) := by
  have hNnt : ∀ n, Nn n ≠ ⊤ := fun n => ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (hNn n)
  by_cases hP : P = ⊤
  · rw [if_pos hP]
    simp only [not_top_lt, false_iff, not_exists, not_lt]
    intro n
    have := hsum n
    rw [hP, top_add] at this
    rcases ENNReal.add_eq_top.1 this with h | h
    · rw [h]; exact le_top
    · exact absurd h (hNnt n)
  rw [if_neg hP]
  lift P to NNReal using hP with p
  have hQt : ∀ n, Q n ≠ ⊤ := fun n => by
    intro h; have := hsum n; rw [h, top_add] at this
    exact (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.natCast_ne_top n⟩) this.symm
  have hreal : ∀ n, (Q n).toReal + (Nn n).toReal = p + n := fun n => by
    have := congrArg ENNReal.toReal (hsum n)
    rwa [ENNReal.toReal_add (hQt n) (hNnt n),
      ENNReal.toReal_add ENNReal.coe_ne_top (ENNReal.natCast_ne_top n), ENNReal.coe_toReal,
      ENNReal.toReal_natCast] at this
  have hR : (∃ n : ℕ, Q n < ENNReal.ofReal (c + n)) ↔ ∃ n : ℕ, (p : ℝ) - c < (Nn n).toReal := by
    refine exists_congr fun n => ?_
    rw [ENNReal.lt_ofReal_iff_toReal_lt (hQt n)]
    have := hreal n
    constructor <;> intro h <;> linarith
  rw [hR]
  have hle : ∀ n, Nn n ≤ N := fun n => hsup ▸ le_iSup Nn n
  have hex : ∀ r : ℝ, ENNReal.ofReal r < N → ∃ n : ℕ, r < (Nn n).toReal := by
    intro r hr
    rw [← hsup] at hr
    obtain ⟨n, hn⟩ := lt_iSup_iff.1 hr
    refine ⟨n, ?_⟩
    have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (hNnt n)).2 hn
    rw [ENNReal.toReal_ofReal'] at this
    exact lt_of_le_of_lt (le_max_left _ _) this
  by_cases hN : N = ⊤
  · rw [hN]
    have hb : ((p : ℝ≥0∞) : EReal) - ((⊤ : ℝ≥0∞) : EReal) = ⊥ := by
      rw [EReal.coe_ennreal_top, EReal.coe_nnreal_eq_coe_real, EReal.sub_top]
    rw [hb]
    simp only [EReal.bot_lt_coe, true_iff]
    exact hex _ (hN ▸ ENNReal.ofReal_lt_top)
  · lift N to NNReal using hN with ν
    rw [EReal.coe_nnreal_eq_coe_real, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub,
      EReal.coe_lt_coe_iff]
    constructor
    · intro h
      rcases lt_or_ge ((p : ℝ) - c) 0 with h0 | h0
      · exact ⟨0, lt_of_lt_of_le h0 ENNReal.toReal_nonneg⟩
      · apply hex
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (by simp; linarith)).2 (by linarith)
    · rintro ⟨n, hn⟩
      have := (ENNReal.toReal_le_toReal (hNnt n) ENNReal.coe_ne_top).2 (hle n)
      rw [ENNReal.coe_toReal] at this
      linarith

open BertsekasShreve.AnalyticSelection in
theorem hl_E {S C : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    [IsBorelSpace S] [Nonempty S]
    [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C] [IsBorelSpace C] [Nonempty C]
    (T : S × C → Measure S) (hT : Measurable T) (hTp : ∀ z, IsProbabilityMeasure (T z))
    (J : S → EReal) (hJ : ∀ c : ℝ, AnalyticSet {x | J x < (c : EReal)}) (c : ℝ) :
    AnalyticSet {z | extInt (fun h => ∫⁻ y, h y ∂(T z)) J < (c : EReal)} := by
  haveI : T2Space S := bf_t2
  have hJm : ∀ ν : Measure S, IsProbabilityMeasure ν → AEMeasurable J ν := fun ν _ =>
    (bf_nullMeasurable_of_lt ν J (fun c => bf_analytic_null ν _ (hJ c))).aemeasurable
  have : {z | extInt (fun h => ∫⁻ y, h y ∂(T z)) J < (c : EReal)} =
      ⋃ n : ℕ, {z | ∫⁻ y, (J y + ((n : ℝ) : EReal)).toENNReal ∂(T z) <
        ENNReal.ofReal (c + n)} := by
    ext z
    simp only [mem_setOf_eq, mem_iUnion]
    haveI := hTp z
    exact hl_key _ _ _ (fun n => ∫⁻ y, min (negPart J y) (n : ℝ≥0∞) ∂(T z))
      (fun n => hl_int _ J (hJm _ inferInstance) n)
      (fun n => by
        refine (lintegral_mono fun y => min_le_right _ _).trans ?_
        rw [lintegral_const, measure_univ, mul_one])
      (hl_sup _ J (hJm _ inferInstance)) c
  rw [this]
  exact AnalyticSet.iUnion fun n => hl_step1 T hT hTp _
    (hl_comp J hJ _ (hl_phi_cont n) (hl_phi_mono n)
    (by show ((⊤ : EReal) + ((n : ℝ) : EReal)).toENNReal = ⊤; rw [EReal.top_add_coe]; rfl)) _

lemma hl_t_meas {S C W : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [TopologicalSpace C] [MeasurableSpace C] [MeasurableSpace W] (M : Model S C W) :
    Measurable M.t := by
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

lemma hl_t_prob {S C W : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [TopologicalSpace C] [MeasurableSpace C] [MeasurableSpace W] (M : Model S C W) (z : S × C) :
    IsProbabilityMeasure (M.t z) := by
  haveI := M.p_markov
  unfold Model.t
  exact Measure.isProbabilityMeasure_map (M.f_measurable.comp (by fun_prop)).aemeasurable

open BertsekasShreve.FiniteHorizon in
lemma hl_badd_lt (a b : EReal) (c : ℝ) :
    badd a b < (c : EReal) ↔ ∃ q : ℚ, a < ((q : ℝ) : EReal) ∧ b < ((c - q : ℝ) : EReal) := by
  unfold badd
  constructor
  · intro h
    split_ifs at h with hab
    · exact absurd h not_top_lt
    · push_neg at hab
      obtain ⟨ha, hb⟩ := hab
      induction a using EReal.rec with
      | top => exact absurd rfl ha
      | bot =>
        induction b using EReal.rec with
        | top => exact absurd rfl hb
        | bot => exact ⟨0, EReal.bot_lt_coe _, EReal.bot_lt_coe _⟩
        | coe s =>
          obtain ⟨q, hq⟩ := exists_rat_lt (c - s)
          exact ⟨q, EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.2 (by linarith)⟩
      | coe r =>
        induction b using EReal.rec with
        | top => exact absurd rfl hb
        | bot =>
          obtain ⟨q, hq⟩ := exists_rat_gt r
          exact ⟨q, EReal.coe_lt_coe_iff.2 hq, EReal.bot_lt_coe _⟩
        | coe s =>
          have h' : r + s < c := by exact_mod_cast h
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r < c - s by linarith)
          exact ⟨q, EReal.coe_lt_coe_iff.2 hq1, EReal.coe_lt_coe_iff.2 (by linarith)⟩
  · rintro ⟨q, ha, hb⟩
    have ha' : a ≠ ⊤ := ne_top_of_lt ha
    have hb' : b ≠ ⊤ := ne_top_of_lt hb
    rw [if_neg (by push_neg; exact ⟨ha', hb'⟩)]
    calc a + b < ((q : ℝ) : EReal) + ((c - q : ℝ) : EReal) := EReal.add_lt_add ha hb
      _ = (c : EReal) := by rw [← EReal.coe_add]; congr 1; ring

lemma hl_mul_lt {α : ℝ} (hα : 0 < α) (E : EReal) (d : ℝ) :
    (α : EReal) * E < (d : EReal) ↔ E < ((d / α : ℝ) : EReal) := by
  induction E using EReal.rec with
  | bot => simp [EReal.coe_mul_bot_of_pos hα]
  | top => simp [EReal.coe_mul_top_of_pos hα]
  | coe r =>
    rw [← EReal.coe_mul, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff, lt_div_iff₀ hα, mul_comm]

end BertsekasShreve.BorelFinite.HLsa

open BertsekasShreve.BorelFinite

theorem solution {S C W : Type*}
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [BertsekasShreve.AnalyticSelection.IsBorelSpace S] [Nonempty S]
    [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C] [BertsekasShreve.AnalyticSelection.IsBorelSpace C] [Nonempty C]
    [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W] [BertsekasShreve.AnalyticSelection.IsBorelSpace W] [Nonempty W]
    (M : Model S C W)
    (J : S → EReal) (hJ : IsLowerSemianalyticOn Set.univ J) :
    IsLowerSemianalyticOn M.Γ (H M J) := by
  haveI : T2Space S := BertsekasShreve.BorelFinite.HLsa.bf_t2
  haveI : T2Space C := BertsekasShreve.BorelFinite.HLsa.bf_t2
  have hJ' : ∀ c : ℝ, MeasureTheory.AnalyticSet {x | J x < (c : EReal)} := fun c => by
    simpa using hJ.2 c
  have hE := fun d : ℝ => BertsekasShreve.BorelFinite.HLsa.hl_E M.t
    (BertsekasShreve.BorelFinite.HLsa.hl_t_meas M)
    (BertsekasShreve.BorelFinite.HLsa.hl_t_prob M) J hJ' d
  refine ⟨M.g_lsa.1, fun c => ?_⟩
  have : {z | z ∈ M.Γ ∧ H M J z < (c : EReal)} = ⋃ q : ℚ,
      {z | z ∈ {z : S × C | z.2 ∈ M.U z.1} ∧ M.g z < ((q : ℝ) : EReal)} ∩
      {z | extInt (fun h => ∫⁻ y, h y ∂(M.t z)) J < (((c - q) / M.α : ℝ) : EReal)} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, H,
      BertsekasShreve.BorelFinite.HLsa.hl_badd_lt,
      BertsekasShreve.BorelFinite.HLsa.hl_mul_lt M.α_pos, Model.Γ]
    constructor
    · rintro ⟨hz, q, h1, h2⟩; exact ⟨q, ⟨hz, h1⟩, h2⟩
    · rintro ⟨q, ⟨hz, h1⟩, h2⟩; exact ⟨hz, q, h1, h2⟩
  rw [this]
  exact MeasureTheory.AnalyticSet.iUnion fun q =>
    BertsekasShreve.BorelFinite.HLsa.hl_inter (M.g_lsa.2 q) (hE _)
