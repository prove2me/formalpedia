-- Prove2me | solution 1 for BertsekasShreve.BorelFinite.iterate_le_J
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T08:19:35.879828+00:00
-- url     : https://prove2.me/submissions/215b405b-de77-48a4-a047-e5696d170ef6

import Mathlib
import Definitions.hex_02.hex_1c.Def_BertsekasShreve_BorelFinite_Model
import Definitions.hex_4c.hex_ad.Def_BertsekasShreve_BorelFinite_Policy
import Definitions.hex_e6.hex_f5.Def_BertsekasShreve_BorelFinite_Operators
import Definitions.hex_bd.hex_76.Def_BertsekasShreve_BorelFinite_CondCost
import Theorems.hex_aa.hex_44.Thm_BertsekasShreve_BorelFinite_J_eq_condCost

namespace BertsekasShreve.BorelFinite.ILJ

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


lemma tE (r : ℝ) : ((r : EReal)).toENNReal = ENNReal.ofReal r := by
  rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top r), EReal.toReal_coe]

lemma esub_fin {A B : ℝ≥0∞} (hA : A ≠ ⊤) (hB : B ≠ ⊤) :
    (A : EReal) - B = ((A.toReal - B.toReal : ℝ) : EReal) := by
  rw [EReal.coe_sub, EReal.coe_ennreal_toReal hA, EReal.coe_ennreal_toReal hB]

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

lemma smul_arith {c : ℝ} (hc : 0 < c) (P N : ℝ≥0∞) :
    (if ENNReal.ofReal c * P = ⊤ then ⊤ else
      ((ENNReal.ofReal c * P : ℝ≥0∞) : EReal) - ((ENNReal.ofReal c * N : ℝ≥0∞) : EReal)) =
    (c : EReal) * (if P = ⊤ then ⊤ else (P : EReal) - N) := by
  rcases eq_or_ne P ⊤ with rfl | hP
  · simp [ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne', EReal.coe_mul_top_of_pos hc]
  have hcP : ENNReal.ofReal c * P ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP
  rw [if_neg hcP, if_neg hP]
  rcases eq_or_ne N ⊤ with rfl | hN
  · rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne']
    obtain ⟨a, ha⟩ : ∃ a : NNReal, ENNReal.ofReal c * P = a :=
      ⟨_, (ENNReal.coe_toNNReal hcP).symm⟩
    rw [ha]
    lift P to NNReal using hP
    simp [EReal.coe_mul_bot_of_pos hc]
  · have hcN : ENNReal.ofReal c * N ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN
    rw [esub_fin hcP hcN, esub_fin hP hN, ← EReal.coe_mul, EReal.coe_eq_coe_iff,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
    ring

lemma extInt_smul {X : Type*} [MeasurableSpace X] (ν : Measure X) {c : ℝ} (hc : 0 < c)
    (f : X → EReal) :
    extInt (fun φ => ∫⁻ x, φ x ∂ν) (fun x => (c : EReal) * f x) =
      (c : EReal) * extInt (fun φ => ∫⁻ x, φ x ∂ν) f := by
  have h1 : ∫⁻ x, BertsekasShreve.BorelFinite.posPart (fun x => (c : EReal) * f x) x ∂ν =
      ENNReal.ofReal c * ∫⁻ x, BertsekasShreve.BorelFinite.posPart f x ∂ν := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun x => toENNReal_coe_mul_pos hc _
  have h2 : ∫⁻ x, BertsekasShreve.BorelFinite.negPart (fun x => (c : EReal) * f x) x ∂ν =
      ENNReal.ofReal c * ∫⁻ x, BertsekasShreve.BorelFinite.negPart f x ∂ν := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun x => toENNReal_neg_coe_mul_pos hc _
  unfold extInt; beta_reduce; rw [h1, h2]
  exact smul_arith hc _ _

lemma badd_smul {c : ℝ} (hc : 0 < c) (a b : EReal) :
    badd ((c : EReal) * a) ((c : EReal) * b) = (c : EReal) * badd a b := by
  have hct : ∀ e : EReal, (c : EReal) * e = ⊤ ↔ e = ⊤ := by
    intro e
    induction e using EReal.rec with
    | bot => simp [EReal.coe_mul_bot_of_pos hc]
    | top => simp [EReal.coe_mul_top_of_pos hc]
    | coe r => simp [← EReal.coe_mul]
  unfold badd
  simp only [hct]
  split_ifs with h
  · simp [EReal.coe_mul_top_of_pos hc]
  · push Not at h
    obtain ⟨ha, hb⟩ := h
    induction a using EReal.rec with
    | top => exact absurd rfl ha
    | bot =>
      induction b using EReal.rec with
      | top => exact absurd rfl hb
      | bot => simp [EReal.coe_mul_bot_of_pos hc]
      | coe r => simp [EReal.coe_mul_bot_of_pos hc, ← EReal.coe_mul]
    | coe s =>
      induction b using EReal.rec with
      | top => exact absurd rfl hb
      | bot => simp [EReal.coe_mul_bot_of_pos hc, ← EReal.coe_mul]
      | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
          ← EReal.coe_mul]; congr 1; ring

lemma bf_extInt_mono {X : Type*} [MeasurableSpace X] (ν : Measure X) {f f' : X → EReal}
    (h : ∀ y, f y ≤ f' y) :
    extInt (fun h => ∫⁻ y, h y ∂ν) f ≤ extInt (fun h => ∫⁻ y, h y ∂ν) f' := by
  have hP : ∫⁻ y, posPart f y ∂ν ≤ ∫⁻ y, posPart f' y ∂ν :=
    lintegral_mono fun y => EReal.toENNReal_le_toENNReal (h y)
  have hN : ∫⁻ y, negPart f' y ∂ν ≤ ∫⁻ y, negPart f y ∂ν :=
    lintegral_mono fun y => EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (h y))
  unfold extInt
  simp only
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (top_le_iff.1 (h1 ▸ hP)) h2
  · exact le_top
  · exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.2 hP)
      (EReal.coe_ennreal_le_coe_ennreal_iff.2 hN)

open BertsekasShreve.FiniteHorizon in
lemma bf_badd_mono {a a' b b' : EReal} (ha : a ≤ a') (hb : b ≤ b') : badd a b ≤ badd a' b' := by
  unfold badd
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2
    rcases h1 with h1 | h1
    · left; rw [h1] at ha; exact top_le_iff.1 ha
    · right; rw [h1] at hb; exact top_le_iff.1 hb
  · exact le_top
  · exact add_le_add ha hb

lemma extInt_ge_of_ae {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (f : X → EReal) (c : EReal) (h : ∀ᵐ y ∂ν, c ≤ f y) :
    c ≤ extInt (fun h => ∫⁻ y, h y ∂ν) f := by
  induction c using EReal.rec with
  | bot => exact bot_le
  | top =>
    have hP : ∫⁻ y, posPart f y ∂ν = ⊤ := by
      have : ∀ᵐ y ∂ν, posPart f y = ⊤ := by
        filter_upwards [h] with y hy
        simp [posPart, top_le_iff.1 hy]
      rw [lintegral_congr_ae this]; simp
    unfold extInt; simp only; rw [if_pos hP]
  | coe r =>
    have hP : ENNReal.ofReal r ≤ ∫⁻ y, posPart f y ∂ν := by
      calc ENNReal.ofReal r = ∫⁻ _y, ENNReal.ofReal r ∂ν := by simp
        _ ≤ _ := lintegral_mono_ae (by
          filter_upwards [h] with y hy
          exact (EReal.real_coe_toENNReal r) ▸ EReal.toENNReal_le_toENNReal hy)
    have hN : ∫⁻ y, negPart f y ∂ν ≤ ENNReal.ofReal (-r) := by
      calc ∫⁻ y, negPart f y ∂ν ≤ ∫⁻ _y, ENNReal.ofReal (-r) ∂ν := lintegral_mono_ae (by
          filter_upwards [h] with y hy
          have := EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 hy)
          rw [← EReal.coe_neg, EReal.real_coe_toENNReal] at this
          exact this)
        _ = ENNReal.ofReal (-r) := by simp
    unfold extInt; simp only
    split_ifs with hPt
    · exact le_top
    have hNt : ∫⁻ y, negPart f y ∂ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hN
    rw [← EReal.coe_ennreal_toReal hPt, ← EReal.coe_ennreal_toReal hNt, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    have h1 := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hPt).2 hP
    have h2 := (ENNReal.toReal_le_toReal hNt ENNReal.ofReal_ne_top).2 hN
    rw [ENNReal.toReal_ofReal'] at h1 h2
    have := le_max_left r 0
    have := le_max_left (-r) 0
    have : max (-r) 0 = max r 0 - r := by
      rcases le_total r 0 with h | h
      · rw [max_eq_left (by linarith), max_eq_right h]; ring
      · rw [max_eq_right (by linarith), max_eq_left h]; ring
    linarith


variable {S C W : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [TopologicalSpace C] [MeasurableSpace C] [MeasurableSpace W]

lemma kernel_eq (M : Model S C W) (π : Policy M) {n : ℕ} (hn : n < M.N) (h : Hist S C n) :
    π.kernel n h = (π.μ ⟨n, hn⟩).toFun h := by
  simp only [Policy.kernel, dif_pos hn]

lemma kernel_prob (M : Model S C W) (π : Policy M) {n : ℕ} (hn : n < M.N) (h : Hist S C n) :
    IsProbabilityMeasure (π.kernel n h) := by
  rw [kernel_eq M π hn]; exact (π.μ ⟨n, hn⟩).isProb h

lemma kernel_ae_U (M : Model S C W) [T2Space S] [T2Space C] [OpensMeasurableSpace C]
    (π : Policy M) {n : ℕ} (hn : n < M.N) (h : Hist S C n) :
    ∀ᵐ u ∂(π.kernel n h), u ∈ M.U h.2 := by
  haveI := kernel_prob M π hn h
  have hU : NullMeasurableSet (M.U h.2) (π.kernel n h) :=
    bf_analytic_null _ _ (bf_section_analytic M.Γ_analytic h.2)
  have h1 : π.kernel n h (M.U h.2) = 1 := by rw [kernel_eq M π hn]; exact π.feasible ⟨n, hn⟩ h
  exact mem_ae_iff.2 ((prob_compl_eq_zero_iff₀ hU).2 h1)

lemma condCost_ge (M : Model S C W) [T2Space S] [T2Space C] [OpensMeasurableSpace C]
    (π : Policy M) : ∀ j n (h : Hist S C n), n + j ≤ M.N →
      ((M.α ^ n : ℝ) : EReal) * (T M)^[j] (J0 S) h.2 ≤ condCost M π j n h
  | 0, n, h, _ => by simp [condCost, J0]
  | j + 1, n, h, hnj => by
    have hn : n < M.N := by omega
    haveI := kernel_prob M π hn h
    have hpos : ∀ m : ℕ, 0 < M.α ^ m := fun m => pow_pos M.α_pos m
    let Wj := (T M)^[j] (J0 S)
    have e1 : ∀ u : C, ((M.α ^ (n + 1) : ℝ) : EReal) *
          extInt (fun φ => ∫⁻ y, φ y ∂(M.t (h.2, u))) Wj ≤
        extInt (fun φ => ∫⁻ y, φ y ∂(M.t (h.2, u)))
          (fun y => condCost M π j (n + 1)
            ((Fin.snoc (α := fun _ => S × C) h.1 (h.2, u), y) : Hist S C (n + 1))) := by
      intro u
      rw [← extInt_smul _ (hpos (n + 1))]
      exact bf_extInt_mono _ fun y => condCost_ge M π j (n + 1)
        ((Fin.snoc (α := fun _ => S × C) h.1 (h.2, u), y) : Hist S C (n + 1)) (by omega)
    have e2 : ∀ u : C, ((M.α ^ n : ℝ) : EReal) * H M Wj (h.2, u) ≤
        badd (((M.α ^ n : ℝ) : EReal) * M.g (h.2, u))
          (extInt (fun φ => ∫⁻ y, φ y ∂(M.t (h.2, u)))
            (fun y => condCost M π j (n + 1)
              ((Fin.snoc (α := fun _ => S × C) h.1 (h.2, u), y) : Hist S C (n + 1)))) := by
      intro u
      refine le_trans (le_of_eq ?_) (bf_badd_mono le_rfl (e1 u))
      rw [pow_succ, EReal.coe_mul, mul_assoc, badd_smul (hpos n)]
      rfl
    have e3 : ((M.α ^ n : ℝ) : EReal) * extInt (fun φ => ∫⁻ u, φ u ∂(π.kernel n h))
        (fun u => H M Wj (h.2, u)) ≤ condCost M π (j + 1) n h := by
      rw [← extInt_smul _ (hpos n)]
      exact bf_extInt_mono _ e2
    refine le_trans ?_ e3
    rw [Function.iterate_succ_apply']
    refine mul_le_mul_of_nonneg_left ?_ (by exact_mod_cast (hpos n).le)
    apply extInt_ge_of_ae
    filter_upwards [kernel_ae_U M π hn h] with u hu
    exact iInf₂_le u hu

end BertsekasShreve.BorelFinite.ILJ

open BertsekasShreve.BorelFinite BertsekasShreve.BorelFinite.ILJ

theorem solution {S C W : Type*}
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [BertsekasShreve.AnalyticSelection.IsBorelSpace S] [Nonempty S]
    [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C] [BertsekasShreve.AnalyticSelection.IsBorelSpace C] [Nonempty C]
    [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W] [BertsekasShreve.AnalyticSelection.IsBorelSpace W] [Nonempty W]
    (M : Model S C W)
    (hF : FPlus M ∨ FMinus M) (π : Policy M) (K : ℕ) (hKN : K ≤ M.N) (x : S) :
    (T M)^[K] (J0 S) x ≤ J M K π x := by
  haveI : T2Space S := bf_t2
  haveI : T2Space C := bf_t2
  rw [J_eq_condCost M hF π K hKN x]
  have := condCost_ge M π K 0 ((Fin.elim0, x) : Hist S C 0) (by omega)
  simpa using this
