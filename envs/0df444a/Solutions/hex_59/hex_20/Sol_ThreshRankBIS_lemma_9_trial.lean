-- Prove2me | solution 1 for ThreshRankBIS.lemma_9_trial
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:39:50.338367+00:00
-- url     : https://prove2.me/submissions/b853aeb2-0c37-4897-879f-228f48bfe1a6

import Mathlib
import Definitions.hex_ca.hex_fd.Def_ThreshRankBIS_unionTrial

section
set_option autoImplicit false
open Finset MeasureTheory

namespace ThreshRankBIS.Dev.L9a
open ThreshRankBIS

instance (M : ℕ) [NeZero M] : IsProbabilityMeasure (queryMeasure M) := by
  unfold queryMeasure; infer_instance

lemma uniform_real {M : ℕ} [NeZero M] (S : Finset (Fin M)) :
    ((PMF.uniformOfFintype (Fin M)).toMeasure).real (S : Set (Fin M)) = (#S : ℝ) / M := by
  rw [measureReal_def, PMF.toMeasure_uniformOfFintype_apply _ (S.measurableSet)]
  simp

lemma uniform_apply {M : ℕ} [NeZero M] (S : Finset (Fin M)) :
    (PMF.uniformOfFintype (Fin M)).toMeasure (S : Set (Fin M)) = (#S : ENNReal) / M := by
  rw [PMF.toMeasure_uniformOfFintype_apply _ (S.measurableSet)]
  simp

/-- measure of a finite box of the query stream -/
lemma query_box {M : ℕ} [NeZero M] (s : Finset ℕ) (t : ℕ → Finset (Fin M)) :
    (queryMeasure M).real (Set.pi (s : Set ℕ) (fun i => (t i : Set (Fin M))))
      = ∏ i ∈ s, ((#(t i) : ℝ) / M) := by
  unfold queryMeasure
  rw [measureReal_def, Measure.infinitePi_pi _ (fun i _ => (t i).measurableSet),
    ENNReal.toReal_prod]
  exact Finset.prod_congr rfl (fun i _ => uniform_real (t i))

lemma firstContaining_real {α : Type} [DecidableEq α] {M : ℕ} [NeZero M]
    (I : Fin M → Finset α) (J : Finset α) (j : Fin M) (hj : J ⊆ I j) :
    (queryMeasure M).real {ω | firstContaining I J ω = some j} = 1 / (mult I J : ℝ) := by
  classical
  set S : Finset (Fin M) := univ.filter (fun x => J ⊆ I x) with hS
  have hmult : mult I J = #S := by unfold mult; rw [hS]
  have hjS : j ∈ S := by simp [hS, hj]
  have ha : 0 < #S := card_pos.mpr ⟨j, hjS⟩
  have haM : #S ≤ M := by simpa using card_le_univ S
  have hMpos : (0:ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  let t : ℕ → ℕ → Finset (Fin M) := fun r i => if i < r then Sᶜ else {j}
  let E : ℕ → Set (ℕ → Fin M) := fun r =>
    Set.pi (range (r+1) : Set ℕ) (fun i => (t r i : Set (Fin M)))
  have memE : ∀ r ω, ω ∈ E r ↔ (∀ i < r, ¬ J ⊆ I (ω i)) ∧ ω r = j := by
    intro r ω
    simp only [E, t, Set.mem_pi, coe_range, Set.mem_Iio]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · have := h i (by omega)
        rw [if_pos hi] at this
        simpa [hS] using this
      · have := h r (by omega)
        simpa using this
    · rintro ⟨h1, h2⟩ i hi
      split_ifs with hir
      · simpa [hS] using h1 i hir
      · have : i = r := by omega
        subst this; simpa using h2
  have hset : {ω | firstContaining I J ω = some j} = ⋃ r, E r := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, memE]
    unfold firstContaining
    constructor
    · intro h
      split_ifs at h with hex
      refine ⟨Nat.find hex, fun i hi => Nat.find_min hex hi, ?_⟩
      exact Option.some.inj h
    · rintro ⟨r, h1, h2⟩
      have hr : J ⊆ I (ω r) := by rw [h2]; exact hj
      have hex : ∃ r, J ⊆ I (ω r) := ⟨r, hr⟩
      rw [dif_pos hex]
      have : Nat.find hex = r := (Nat.find_eq_iff hex).mpr ⟨hr, h1⟩
      rw [this, h2]
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro a b hab
    refine Set.disjoint_left.mpr (fun ω ha hb => hab ?_)
    rw [memE] at ha hb
    rcases lt_trichotomy a b with h | h | h
    · exact absurd (by rw [ha.2]; exact hj) (hb.1 a h)
    · exact h
    · exact absurd (by rw [hb.2]; exact hj) (ha.1 b h)
  have hmeas : ∀ r, MeasurableSet (E r) := fun r =>
    MeasurableSet.pi (Finset.countable_toSet _) (fun i _ => (t r i).measurableSet)
  set c : ℝ := ((M:ℝ) - #S) / M with hc
  have hE : ∀ r, (queryMeasure M).real (E r) = c ^ r * (1 / M) := by
    intro r
    simp only [E]
    rw [query_box, prod_range_succ]
    congr 1
    · have : ∀ i ∈ range r, ((#(t r i) : ℝ) / M) = c := by
        intro i hi
        simp only [t, if_pos (mem_range.mp hi), card_compl, Fintype.card_fin, hc]
        rw [Nat.cast_sub haM]
      rw [prod_congr rfl this, prod_const, card_range]
    · simp [t]
  rw [hset, measureReal_def, measure_iUnion hdisj hmeas,
    ENNReal.tsum_toReal_eq (fun r => measure_ne_top _ _)]
  simp only [← measureReal_def, hE]
  have hc0 : 0 ≤ c := by
    apply div_nonneg _ hMpos.le
    have : (#S : ℝ) ≤ M := by exact_mod_cast haM
    linarith
  have hc1 : c < 1 := by
    rw [hc, div_lt_one hMpos]
    have : (0:ℝ) < #S := by exact_mod_cast ha
    linarith
  rw [tsum_mul_right, tsum_geometric_of_lt_one hc0 hc1, hmult]
  have : (#S : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have h1c : 1 - c = #S / M := by rw [hc]; field_simp; ring
  rw [h1c]
  field_simp

lemma W0_pos {α : Type} {M : ℕ} [NeZero M] (I : Fin M → Finset α) (lam : ℝ) (hlam : 0 < lam) :
    0 < W0 I lam := by
  unfold W0
  exact sum_pos (fun j _ => pow_pos (by linarith) _) univ_nonempty

lemma term_eq {α : Type} [DecidableEq α] {M : ℕ} [NeZero M] (I : Fin M → Finset α) (lam : ℝ)
    (hlam : 0 < lam) (J : Finset α) (j : Fin M) (h : J ⊆ I j) :
    ((1 + lam) ^ #(I j) / W0 I lam) * (lam / (1 + lam)) ^ #J *
        (1 - lam / (1 + lam)) ^ (#(I j) - #J) = lam ^ #J / W0 I lam := by
  have hq : (1 + lam) ≠ 0 := by positivity
  have hW := (W0_pos I lam hlam).ne'
  have h1 : 1 - lam / (1 + lam) = 1 / (1 + lam) := by field_simp; ring
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (card_le_card h)
  rw [h1, hk, Nat.add_sub_cancel_left, pow_add, div_pow, div_pow, one_pow]
  field_simp

lemma proposal_eq {α : Type} [DecidableEq α] {M : ℕ} [NeZero M] (I : Fin M → Finset α) (lam : ℝ)
    (hlam : 0 < lam) (J : Finset α) :
    proposalProb I lam J = (mult I J : ℝ) * lam ^ #J / W0 I lam := by
  unfold proposalProb mult
  rw [← sum_filter]
  rw [sum_congr rfl (fun j hj => term_eq I lam hlam J j (mem_filter.mp hj).2), sum_const,
    nsmul_eq_mul, mul_div_assoc]

lemma accept_eq {α : Type} [DecidableEq α] {M : ℕ} [NeZero M] (I : Fin M → Finset α) (lam : ℝ)
    (hlam : 0 < lam) (J : Finset α) (hJ : J ∈ unionFamily I) :
    acceptProb I lam J = lam ^ #J / W0 I lam := by
  obtain ⟨j₀, _, hj₀⟩ := mem_biUnion.mp hJ
  have hpos : 0 < mult I J := by
    unfold mult
    exact card_pos.mpr ⟨j₀, mem_filter.mpr ⟨mem_univ _, mem_powerset.mp hj₀⟩⟩
  have hne : (mult I J : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  unfold acceptProb
  rw [← sum_filter]
  have : ∀ j ∈ univ.filter (fun j => J ⊆ I j),
      ((1 + lam) ^ #(I j) / W0 I lam) * (lam / (1 + lam)) ^ #J *
        (1 - lam / (1 + lam)) ^ (#(I j) - #J) *
        (queryMeasure M).real {ω | firstContaining I J ω = some j}
        = lam ^ #J / W0 I lam * (1 / (mult I J : ℝ)) := by
    intro j hj
    have h := (mem_filter.mp hj).2
    rw [term_eq I lam hlam J j h, firstContaining_real I J j h]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  have : #(univ.filter (fun j => J ⊆ I j)) = mult I J := rfl
  rw [this]
  field_simp

lemma unionWeight_pos {α : Type} [DecidableEq α] {M : ℕ} [NeZero M] (I : Fin M → Finset α)
    (lam : ℝ) (hlam : 0 < lam) : 0 < unionWeight I lam := by
  unfold unionWeight
  refine sum_pos (fun J _ => pow_pos hlam _) ⟨∅, ?_⟩
  exact mem_biUnion.mpr ⟨0, mem_univ _, empty_mem_powerset _⟩

/-- the number of query strings of length `r` that avoid their history-dependent targets -/
lemma card_avoid {M : ℕ} [NeZero M] (r : ℕ) (h : List (Fin M) → Fin M) :
    #(univ.filter (fun v : Fin r → Fin M => ∀ i : Fin r,
      v i ≠ h (List.ofFn (fun i' : Fin i.val => v ⟨i'.val, i'.isLt.trans i.isLt⟩))))
      = (M - 1) ^ r := by
  classical
  let Φ : (Fin r → Fin M) → (Fin r → Fin M) := fun v i =>
    v i - h (List.ofFn (fun i' : Fin i.val => v ⟨i'.val, i'.isLt.trans i.isLt⟩))
  have inj : Function.Injective Φ := by
    intro a b hab
    have : ∀ n, ∀ i : Fin r, i.val = n → a i = b i := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro i hi
        have e : (fun i' : Fin i.val => a ⟨i'.val, i'.isLt.trans i.isLt⟩)
            = (fun i' : Fin i.val => b ⟨i'.val, i'.isLt.trans i.isLt⟩) := by
          funext i'
          exact ih i'.val (hi ▸ i'.isLt) _ rfl
        have := congrFun hab i
        simp only [Φ, e] at this
        exact sub_left_inj.mp this
    funext i
    exact this i.val i rfl
  have bij : Function.Bijective Φ := Finite.injective_iff_bijective.mp inj
  have : #(univ.filter (fun v : Fin r → Fin M => ∀ i : Fin r,
      v i ≠ h (List.ofFn (fun i' : Fin i.val => v ⟨i'.val, i'.isLt.trans i.isLt⟩))))
      = #(Fintype.piFinset (fun _ : Fin r => (univ : Finset (Fin M)).erase 0)) := by
    refine card_bij (fun v _ => Φ v) ?_ (fun a _ b _ hab => inj hab) ?_
    · intro v hv
      rw [Fintype.mem_piFinset]
      intro i
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      exact sub_ne_zero.mpr ((mem_filter.mp hv).2 i)
    · intro w hw
      obtain ⟨v, rfl⟩ := bij.2 w
      refine ⟨v, mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩, rfl⟩
      rw [Fintype.mem_piFinset] at hw
      exact sub_ne_zero.mp (mem_erase.mp (hw i)).1
  rw [this, Fintype.card_piFinset]
  simp

lemma query_avoid {M : ℕ} [NeZero M] (r : ℕ) (h : List (Fin M) → Fin M) :
    (queryMeasure M) {ω | ∀ i < r, ω i ≠ h (List.ofFn (fun i' : Fin i => ω i'))}
      = (((M - 1) ^ r : ℕ) : ENNReal) * ((M : ENNReal)⁻¹) ^ r := by
  classical
  set T := univ.filter (fun v : Fin r → Fin M => ∀ i : Fin r,
      v i ≠ h (List.ofFn (fun i' : Fin i.val => v ⟨i'.val, i'.isLt.trans i.isLt⟩))) with hT
  let C : (Fin r → Fin M) → Set (ℕ → Fin M) := fun v =>
    Set.pi (range r : Set ℕ) (fun i => if hi : i < r then {v ⟨i, hi⟩} else Set.univ)
  have memC : ∀ v ω, ω ∈ C v ↔ ∀ i : Fin r, ω i.val = v i := by
    intro v ω
    simp only [C, Set.mem_pi, coe_range, Set.mem_Iio]
    constructor
    · intro H i
      have := H i.val i.isLt
      rw [dif_pos i.isLt] at this
      simpa using this
    · intro H i hi
      rw [dif_pos hi]
      simpa using H ⟨i, hi⟩
  have hset : {ω | ∀ i < r, ω i ≠ h (List.ofFn (fun i' : Fin i => ω i'))} = ⋃ v ∈ T, C v := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop, memC]
    constructor
    · intro H
      refine ⟨fun i => ω i.val, ?_, fun i => rfl⟩
      rw [hT, mem_filter]
      exact ⟨mem_univ _, fun i => H i.val i.isLt⟩
    · rintro ⟨v, hv, H⟩ i hi
      have := (mem_filter.mp hv).2 ⟨i, hi⟩
      have e : (fun i' : Fin i => ω i') = (fun i' : Fin i => v ⟨i'.val, i'.isLt.trans hi⟩) := by
        funext i'
        exact H ⟨i'.val, i'.isLt.trans hi⟩
      rw [e]
      have e2 : ω i = v ⟨i, hi⟩ := H ⟨i, hi⟩
      rw [e2]
      exact this
  have hmeas : ∀ v, MeasurableSet (C v) := fun v =>
    MeasurableSet.pi (Finset.countable_toSet _) (fun i _ => by
      split_ifs
      · exact measurableSet_singleton _
      · exact MeasurableSet.univ)
  have hC : ∀ v, queryMeasure M (C v) = ((M : ENNReal)⁻¹) ^ r := by
    intro v
    unfold queryMeasure
    simp only [C]
    rw [Measure.infinitePi_pi]
    · have : ∀ i ∈ range r, (PMF.uniformOfFintype (Fin M)).toMeasure
          (if hi : i < r then {v ⟨i, hi⟩} else Set.univ) = (M : ENNReal)⁻¹ := by
        intro i hi
        rw [dif_pos (mem_range.mp hi), ← coe_singleton, uniform_apply]
        simp
      rw [prod_congr rfl this, prod_const, card_range]
    · intro i _
      split_ifs
      · exact measurableSet_singleton _
      · exact MeasurableSet.univ
  rw [hset, measure_biUnion_finset _ (fun v _ => hmeas v)]
  · rw [sum_congr rfl (fun v _ => hC v), sum_const, nsmul_eq_mul, hT, card_avoid]
  · intro a _ b _ hab
    refine Set.disjoint_left.mpr (fun ω ha hb => hab ?_)
    rw [memC] at ha hb
    funext i
    rw [← ha i, hb i]

lemma clause6 {M : ℕ} [NeZero M] {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (g : Ω → List (Fin M) → Fin M)
    (hg : ∀ l, Measurable (fun η => g η l)) (r : ℕ) :
    (ν.prod (queryMeasure M)).real
        {p | ∀ i < r, p.2 i ≠ g p.1 (List.ofFn (fun i' : Fin i => p.2 i'))} =
      (1 - 1 / (M : ℝ)) ^ r := by
  have hM : 1 ≤ M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hMpos : (0:ℝ) < M := by exact_mod_cast hM
  set A := {p : Ω × (ℕ → Fin M) | ∀ i < r, p.2 i ≠ g p.1 (List.ofFn (fun i' : Fin i => p.2 i'))}
    with hA
  have hmeas : MeasurableSet A := by
    have : A = ⋂ i, ⋂ (_ : i < r),
        {p : Ω × (ℕ → Fin M) | p.2 i ≠ g p.1 (List.ofFn (fun i' : Fin i => p.2 i'))} := by
      ext p; simp [hA]
    rw [this]
    refine MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ => ?_))
    have h1 : Measurable (fun q : Ω × (Fin i → Fin M) => g q.1 (List.ofFn q.2)) :=
      measurable_from_prod_countable_left (fun v => hg (List.ofFn v))
    have h2 : Measurable (fun p : Ω × (ℕ → Fin M) =>
        g p.1 (List.ofFn (fun i' : Fin i => p.2 i'))) :=
      h1.comp (measurable_fst.prodMk (measurable_pi_lambda _ (fun i' =>
        (measurable_pi_apply (i' : ℕ)).comp measurable_snd)))
    have h3 : Measurable (fun p : Ω × (ℕ → Fin M) => p.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact (measurableSet_eq_fun h3 h2).compl
  have hsec : ∀ η : Ω, queryMeasure M (Prod.mk η ⁻¹' A)
      = (((M - 1) ^ r : ℕ) : ENNReal) * ((M : ENNReal)⁻¹) ^ r := fun η =>
    query_avoid r (g η)
  rw [measureReal_def, Measure.prod_apply hmeas]
  simp only [hsec]
  rw [lintegral_const, measure_univ, mul_one, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_pow,
    Nat.cast_sub hM, ← mul_pow]
  congr 1
  push_cast
  field_simp

end ThreshRankBIS.Dev.L9a

namespace ThreshRankBIS
open ThreshRankBIS.Dev.L9a

theorem chk_lemma_9_trial {α : Type} [DecidableEq α] {M : ℕ} [NeZero M] (I : Fin M → Finset α)
    (lam : ℝ) (hlam : 0 < lam) :
    (∀ J : Finset α, proposalProb I lam J = (mult I J : ℝ) * lam ^ #J / W0 I lam) ∧
    (∀ (J : Finset α) (j : Fin M), J ⊆ I j →
      (queryMeasure M).real {ω | firstContaining I J ω = some j} = 1 / (mult I J : ℝ)) ∧
    (∀ J ∈ unionFamily I, acceptProb I lam J = lam ^ #J / W0 I lam) ∧
    (∑ J ∈ unionFamily I, acceptProb I lam J = unionWeight I lam / W0 I lam) ∧
    (∀ J ∈ unionFamily I,
      acceptProb I lam J / (unionWeight I lam / W0 I lam) = lam ^ #J / unionWeight I lam) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      (g : Ω → List (Fin M) → Fin M), (∀ l, Measurable (fun η => g η l)) →
      ∀ r : ℕ, 1 ≤ r →
        (ν.prod (queryMeasure M)).real
            {p | ∀ i < r, p.2 i ≠ g p.1 (List.ofFn (fun i' : Fin i => p.2 i'))} =
          (1 - 1 / (M : ℝ)) ^ r ∧
        (1 - 1 / (M : ℝ)) ^ r ≤ Real.exp (-(r : ℝ) / M)) := by
  refine ⟨proposal_eq I lam hlam, fun J j h => firstContaining_real I J j h,
    accept_eq I lam hlam, ?_, ?_, ?_⟩
  · rw [sum_congr rfl (accept_eq I lam hlam), ← sum_div]
    rfl
  · intro J hJ
    have hW := (W0_pos I lam hlam).ne'
    have hZ := (unionWeight_pos I lam hlam).ne'
    rw [accept_eq I lam hlam J hJ]
    field_simp
  · intro Ω _ ν _ g hg r _
    refine ⟨clause6 ν g hg r, ?_⟩
    have hM : (1:ℝ) ≤ M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
    have h0 : 0 ≤ 1 - 1 / (M : ℝ) := by
      have : 1 / (M:ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hM
      linarith
    have h1 : 1 - 1 / (M : ℝ) ≤ Real.exp (-(1 / (M:ℝ))) := Real.one_sub_le_exp_neg _
    calc (1 - 1 / (M : ℝ)) ^ r ≤ (Real.exp (-(1 / (M:ℝ)))) ^ r := pow_le_pow_left₀ h0 h1 r
      _ = Real.exp (-(r : ℝ) / M) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

end ThreshRankBIS
end

theorem solution : type_of% @ThreshRankBIS.chk_lemma_9_trial := @ThreshRankBIS.chk_lemma_9_trial
