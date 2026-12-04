-- Prove2me | solution 1 for StochMatchPoly.eq_7
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:35:03.517445+00:00
-- url     : https://prove2.me/submissions/ad455a0e-3317-48dd-9e40-f60998f3137f

import Mathlib
import Definitions.hex_19.hex_bc.Def_StochMatchPoly_edgeLaw
import Definitions.hex_22.hex_02.Def_StochMatchPoly_perturbedCover
import Theorems.hex_58.hex_05.Thm_StochMatchPoly_lemma_3_2

section
open Classical MeasureTheory

namespace StochMatchPoly.Dev.Com

open StochMatchPoly

variable {V : Type*} [Fintype V]

noncomputable def unif : Measure ℝ := (2 : ENNReal)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-1) 1)

instance : IsProbabilityMeasure unif := by
  constructor
  rw [unif, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

instance : NullSingletonClass unif := by
  constructor
  intro x
  rw [unif, Measure.smul_apply, measure_singleton, smul_zero]

lemma xiLaw_eq : xiLaw V = Measure.pi fun _ : V => unif := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [xiLaw, Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
  simp only [unif, Measure.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

instance : IsProbabilityMeasure (xiLaw V) := by
  rw [xiLaw_eq]; infer_instance

lemma mp_update (v : V) :
    MeasurePreserving (fun p : (V → ℝ) × ℝ => Function.update p.1 v p.2)
      ((xiLaw V).prod unif) (xiLaw V) := by
  have hm : Measurable (fun p : (V → ℝ) × ℝ => Function.update p.1 v p.2) := by
    apply measurable_pi_lambda
    intro a
    by_cases h : a = v
    · subst h; simpa using measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply a).comp measurable_fst
  refine ⟨hm, ?_⟩
  rw [xiLaw_eq]
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun p : (V → ℝ) × ℝ => Function.update p.1 v p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (Function.update s v Set.univ)) ×ˢ s v := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      constructor
      · intro a
        by_cases ha : a = v
        · subst ha; simp
        · rw [Function.update_of_ne ha]
          simpa [Function.update_of_ne ha] using h a
      · simpa using h v
    · rintro ⟨h1, h2⟩ a
      by_cases ha : a = v
      · subst ha; simpa using h2
      · rw [Function.update_of_ne ha]
        simpa [Function.update_of_ne ha] using h1 a
  rw [this, Measure.prod_prod, Measure.pi_pi]
  have e : (fun i => unif (Function.update s v Set.univ i)) =
      Function.update (fun i => unif (s i)) v 1 := by
    funext i
    by_cases hi : i = v
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  rw [e, Finset.prod_update_of_mem (Finset.mem_univ v), one_mul, mul_comm,
    Finset.sdiff_singleton_eq_erase]
  exact Finset.mul_prod_erase Finset.univ (fun i => unif (s i)) (Finset.mem_univ v)

lemma meas_coverScore (θ : V → ℝ) (L : Finset (Sym2 V)) :
    Measurable (fun ξ : V → ℝ => coverScore (θ + ξ) L) := by
  unfold coverScore
  apply Finset.measurable_sum
  intro v _
  simp only [Pi.add_apply]
  exact measurable_const.add (measurable_pi_apply v)

lemma meas_ci (S : Finset (Sym2 V)) (θ : V → ℝ) (v : V) :
    Measurable (fun ξ : V → ℝ => coverIndicator S (θ + ξ) v) := by
  unfold coverIndicator
  refine Measurable.ite ?_ measurable_const measurable_const
  apply Measurable.setOf
  refine Measurable.exists fun L => ?_
  refine Measurable.and measurable_const (Measurable.and measurable_const
    (Measurable.and measurable_const ?_))
  refine Measurable.forall fun L' => ?_
  refine Measurable.imp measurable_const (Measurable.imp measurable_const
    (Measurable.imp measurable_const ?_))
  exact Measurable.lt (meas_coverScore θ L') (meas_coverScore θ L)

lemma ci_cases (S : Finset (Sym2 V)) (w : V → ℝ) (v : V) :
    coverIndicator S w v = 0 ∨ coverIndicator S w v = 1 := by
  unfold coverIndicator
  split_ifs <;> simp

lemma ci_nonneg (S : Finset (Sym2 V)) (w : V → ℝ) (v : V) : 0 ≤ coverIndicator S w v := by
  rcases ci_cases S w v with h | h <;> rw [h]; norm_num

lemma ci_le_one (S : Finset (Sym2 V)) (w : V → ℝ) (v : V) : coverIndicator S w v ≤ 1 := by
  rcases ci_cases S w v with h | h <;> rw [h]; norm_num

end StochMatchPoly.Dev.Com
end

section
open Classical MeasureTheory

namespace StochMatchPoly.Dev.Com

open StochMatchPoly

variable {V : Type*} [Fintype V]

lemma ae_tie_ne (θ : V → ℝ) (A B : Finset V) (v : V) (hvA : v ∈ A) (hvB : v ∉ B) :
    ∀ᵐ ξ ∂(xiLaw V), ∑ u ∈ A, (θ + ξ) u ≠ ∑ u ∈ B, (θ + ξ) u := by
  have m : ∀ C : Finset V, Measurable (fun ξ : V → ℝ => ∑ u ∈ C, (θ + ξ) u) := by
    intro C
    refine Finset.measurable_sum _ fun u _ => ?_
    simp only [Pi.add_apply]
    exact measurable_const.add (measurable_pi_apply u)
  have hN : MeasurableSet {ξ : V → ℝ | ∑ u ∈ A, (θ + ξ) u = ∑ u ∈ B, (θ + ξ) u} :=
    measurableSet_eq_fun (m A) (m B)
  rw [ae_iff]
  simp only [not_not]
  have h := mp_update (V := V) v
  rw [← h.measure_preimage hN.nullMeasurableSet, Measure.prod_apply (h.measurable hN)]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun ξ => ?_)
  refine Set.Subsingleton.measure_zero ?_ _
  intro t ht t' ht'
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at ht ht'
  have key : ∀ s : ℝ, ∑ u ∈ A, (θ + Function.update ξ v s) u - ∑ u ∈ B, (θ + Function.update ξ v s) u
      = ∑ u ∈ A, (θ + Function.update ξ v 0) u - ∑ u ∈ B, (θ + Function.update ξ v 0) u + s := by
    intro s
    have e : ∀ u, (θ + Function.update ξ v s) u =
        (θ + Function.update ξ v 0) u + if u = v then s else 0 := by
      intro u
      by_cases hu : u = v
      · subst hu; simp
      · simp [hu]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hvA, if_neg hvB]
    ring
  have a := key t
  have b := key t'
  rw [ht, sub_self] at a
  rw [ht', sub_self] at b
  linarith

lemma ae_generic (θ : V → ℝ) : ∀ᵐ ξ ∂(xiLaw V), IsGeneric (θ + ξ) := by
  unfold IsGeneric
  rw [ae_all_iff]
  intro A
  rw [ae_all_iff]
  intro B
  by_cases hAB : A = B
  · exact ae_of_all _ fun _ h => absurd hAB h
  have : ∃ v, (v ∈ A ∧ v ∉ B) ∨ (v ∈ B ∧ v ∉ A) := by
    by_contra hc
    push Not at hc
    exact hAB (Finset.ext fun v => ⟨(hc v).1, (hc v).2⟩)
  obtain ⟨v, h | h⟩ := this
  · filter_upwards [ae_tie_ne θ A B v h.1 h.2] with ξ hξ _ using hξ
  · filter_upwards [ae_tie_ne θ B A v h.1 h.2] with ξ hξ _ using hξ.symm

/-- For generic weights the indicator is membership in the covered set of any optimal matching. -/
lemma ci_eq_of_generic (S : Finset (Sym2 V)) (w : V → ℝ) (hw : IsGeneric w)
    (M : Finset (Sym2 V)) (hM : M ⊆ S) (mM : IsMatchingSet M)
    (opt : ∀ L ⊆ S, IsMatchingSet L → coverScore w L ≤ coverScore w M) (v : V) :
    coverIndicator S w v = if v ∈ covered M then 1 else 0 := by
  unfold coverIndicator
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨L, hL, mL, hv, h⟩
    by_contra hvM
    exact absurd (h M hM mM hvM) (not_lt.2 (opt L hL mL))
  · intro hv
    refine ⟨M, hM, mM, hv, fun L hL mL hvL => lt_of_le_of_ne (opt L hL mL) ?_⟩
    exact hw (covered L) (covered M) (fun h => hvL (h ▸ hv))

lemma matchings_ne (S : Finset (Sym2 V)) : (S.powerset.filter IsMatchingSet).Nonempty :=
  ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset S, by simp [IsMatchingSet]⟩⟩

lemma le_optScore (S : Finset (Sym2 V)) (w : V → ℝ) (L : Finset (Sym2 V)) (hL : L ⊆ S)
    (mL : IsMatchingSet L) : coverScore w L ≤ optScore S w :=
  Finset.le_sup' (coverScore w) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hL, mL⟩)

lemma exists_optScore (S : Finset (Sym2 V)) (w : V → ℝ) :
    ∃ M ⊆ S, IsMatchingSet M ∧ coverScore w M = optScore S w ∧
      ∀ L ⊆ S, IsMatchingSet L → coverScore w L ≤ coverScore w M := by
  obtain ⟨M, hM, h⟩ := Finset.exists_mem_eq_sup' (matchings_ne S) (coverScore w)
  rw [Finset.mem_filter, Finset.mem_powerset] at hM
  have h' : coverScore w M = optScore S w := h.symm
  exact ⟨M, hM.1, hM.2, h', fun L hL mL => h' ▸ le_optScore S w L hL mL⟩

end StochMatchPoly.Dev.Com
end

section
open Classical MeasureTheory

namespace StochMatchPoly.Dev.Com

open StochMatchPoly

variable {V : Type*} [Fintype V]

/-- Tie-breaking vertex weights with distinct subset sums. -/
noncomputable def tb (v : V) : ℝ := 2 ^ (Fintype.equivFin V v : ℕ)

lemma tb_generic : IsGeneric (tb : V → ℝ) := by
  intro A B hAB h
  apply hAB
  have inj : Function.Injective (fun v : V => (Fintype.equivFin V v : ℕ)) :=
    Fin.val_injective.comp (Fintype.equivFin V).injective
  have e : ∀ C : Finset V,
      ∑ v ∈ C, tb v = ((∑ i ∈ C.image (fun v => (Fintype.equivFin V v : ℕ)), 2 ^ i : ℕ) : ℝ) := by
    intro C
    rw [Finset.sum_image inj.injOn]
    push_cast
    rfl
  rw [e, e, Nat.cast_inj] at h
  exact Finset.image_injective inj (Finset.geomSum_injective le_rfl h)

def LexP (S : Finset (Sym2 V)) (R : Finset (Sym2 V) → Finset (Sym2 V) → Prop)
    (M : Finset (Sym2 V)) : Prop :=
  (M ⊆ S ∧ IsMatchingSet M) ∧ ∀ L, L ⊆ S → IsMatchingSet L →
    R L M ∧ (R M L → coverScore tb L ≤ coverScore tb M)

noncomputable def pick (S : Finset (Sym2 V)) (R : Finset (Sym2 V) → Finset (Sym2 V) → Prop) :
    Finset (Sym2 V) :=
  if h : ∃ M, LexP S R M then h.choose else ∅

/-- A deterministic, measurable choice of an optimal matching. -/
noncomputable def chosen (S : Finset (Sym2 V)) (w : V → ℝ) : Finset (Sym2 V) :=
  pick S (fun L L' => coverScore w L ≤ coverScore w L')

lemma exists_lex (S : Finset (Sym2 V)) (w : V → ℝ) :
    ∃ M, LexP S (fun L L' => coverScore w L ≤ coverScore w L') M := by
  obtain ⟨M0, hM0, mM0, _, opt0⟩ := exists_optScore S w
  set P := S.powerset.filter (fun L => IsMatchingSet L ∧ coverScore w M0 ≤ coverScore w L) with hP
  have hne : P.Nonempty := ⟨M0, by simp [hP, hM0, mM0]⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image P (coverScore tb) hne
  rw [hP, Finset.mem_filter, Finset.mem_powerset] at hM
  refine ⟨M, ⟨hM.1, hM.2.1⟩, fun L hL mL => ⟨(opt0 L hL mL).trans hM.2.2, fun h => ?_⟩⟩
  refine hmax L ?_
  rw [hP, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hL, mL, hM.2.2.trans h⟩

lemma chosen_spec (S : Finset (Sym2 V)) (w : V → ℝ) :
    LexP S (fun L L' => coverScore w L ≤ coverScore w L') (chosen S w) := by
  unfold chosen pick
  rw [dif_pos (exists_lex S w)]
  exact (exists_lex S w).choose_spec

lemma meas_chosen_comp {α : Type*} (S : Finset (Sym2 V)) (θ : V → ℝ)
    (g : Finset (Sym2 V) → α) [MeasurableSpace α] :
    Measurable (fun ξ : V → ℝ => g (chosen S (θ + ξ))) := by
  have h1 : Measurable (fun ξ : V → ℝ => fun L L' : Finset (Sym2 V) =>
      coverScore (θ + ξ) L ≤ coverScore (θ + ξ) L') := by
    refine measurable_pi_lambda _ fun L => measurable_pi_lambda _ fun L' => ?_
    exact measurableSet_setOf.1 (measurableSet_le (meas_coverScore θ L) (meas_coverScore θ L'))
  have h2 : Measurable (fun R : Finset (Sym2 V) → Finset (Sym2 V) → Prop => g (pick S R)) :=
    measurable_of_finite _
  exact h2.comp h1

lemma eventually_perturb (S : Finset (Sym2 V)) (w : V → ℝ) :
    ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      IsGeneric (w + ε • (tb : V → ℝ)) ∧ IsOptCovered S (w + ε • (tb : V → ℝ)) (covered (chosen S w)) := by
  have score : ∀ (ε : ℝ) (L : Finset (Sym2 V)),
      coverScore (w + ε • (tb : V → ℝ)) L = coverScore w L + ε * coverScore tb L := by
    intro ε L
    simp [coverScore, Finset.sum_add_distrib, Finset.mul_sum]
  have lt : ∀ a b c d : ℝ, a < b → ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), a + ε * c < b + ε * d := by
    intro a b c d hab
    apply nhdsWithin_le_nhds
    have c1 : Filter.Tendsto (fun ε : ℝ => a + ε * c) (nhds 0) (nhds a) := by
      have : Continuous (fun ε : ℝ => a + ε * c) := by fun_prop
      simpa using this.tendsto 0
    have c2 : Filter.Tendsto (fun ε : ℝ => b + ε * d) (nhds 0) (nhds b) := by
      have : Continuous (fun ε : ℝ => b + ε * d) := by fun_prop
      simpa using this.tendsto 0
    exact c1.eventually_lt c2 hab
  have gen : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), IsGeneric (w + ε • (tb : V → ℝ)) := by
    unfold IsGeneric
    rw [Filter.eventually_all]
    intro A
    rw [Filter.eventually_all]
    intro B
    by_cases hAB : A = B
    · exact Filter.Eventually.of_forall fun _ h => absurd hAB h
    have e : ∀ (ε : ℝ) (C : Finset V),
        ∑ v ∈ C, (w + ε • (tb : V → ℝ)) v = ∑ v ∈ C, w v + ε * ∑ v ∈ C, tb v := by
      intro ε C
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    simp only [e]
    rcases lt_trichotomy (∑ v ∈ A, w v) (∑ v ∈ B, w v) with h | h | h
    · filter_upwards [lt _ _ (∑ v ∈ A, tb v) (∑ v ∈ B, tb v) h] with ε hε _ using hε.ne
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) _
      rw [h]
      intro hc
      exact tb_generic A B hAB (mul_left_cancel₀ hε.ne' (add_left_cancel hc))
    · filter_upwards [lt _ _ (∑ v ∈ B, tb v) (∑ v ∈ A, tb v) h] with ε hε _ using hε.ne'
  have opt : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ L : Finset (Sym2 V), L ⊆ S → IsMatchingSet L →
      coverScore (w + ε • (tb : V → ℝ)) L ≤ coverScore (w + ε • (tb : V → ℝ)) (chosen S w) := by
    rw [Filter.eventually_all]
    intro L
    by_cases h : L ⊆ S ∧ IsMatchingSet L
    swap
    · exact Filter.Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ h
    obtain ⟨h1, h2⟩ := (chosen_spec S w).2 L h.1 h.2
    simp only [score]
    rcases h1.lt_or_eq with hlt | heq
    · filter_upwards [lt _ _ (coverScore tb L) (coverScore tb (chosen S w)) hlt] with ε hε _ _
        using hε.le
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) _ _
      rw [heq]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (h2 heq.ge) hε.le) _
  filter_upwards [gen, opt] with ε g o
  exact ⟨g, chosen S w, (chosen_spec S w).1.1, (chosen_spec S w).1.2, rfl, o⟩

/-- For generic weights the indicator is membership in the covered set of the chosen matching. -/
lemma ci_eq_chosen (S : Finset (Sym2 V)) (w : V → ℝ) (hw : IsGeneric w) (v : V) :
    coverIndicator S w v = if v ∈ covered (chosen S w) then 1 else 0 :=
  ci_eq_of_generic S w hw _ (chosen_spec S w).1.1 (chosen_spec S w).1.2
    (fun L hL mL => ((chosen_spec S w).2 L hL mL).1) v

end StochMatchPoly.Dev.Com
end

section
open Classical MeasureTheory

namespace StochMatchPoly.Dev.Cov

variable {α : Type*} [MeasurableSpace α] {β : Type*} [Fintype β]

/-- Bounded measurable functions are integrable. -/
lemma intb {γ : Type*} [MeasurableSpace γ] {μ : Measure γ} [IsFiniteMeasure μ] {f : γ → ℝ}
    (hf : Measurable f) (C : ℝ) (h : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ h)

lemma abs_int_le {γ : Type*} [MeasurableSpace γ] {μ : Measure γ} [IsProbabilityMeasure μ]
    {f : γ → ℝ} (C : ℝ) (h : ∀ x, |f x| ≤ C) : |∫ x, f x ∂μ| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (C := C) (f := f) (ae_of_all _ h)
  simpa using this

lemma split {n : ℕ} (ν : Measure α) [IsProbabilityMeasure ν] (f : (Fin (n+1) → α) → ℝ)
    (hf : Measurable f) (C : ℝ) (h : ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂(Measure.pi fun _ => ν) =
      ∫ a, ∫ y, f (Fin.cons a y) ∂(Measure.pi fun _ : Fin n => ν) ∂ν := by
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) 0).symm
  rw [← mp.integral_comp' f, integral_prod]
  · simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero']
  · exact intb (hf.comp mp.measurable) C fun x => h _

lemma meas_cons {n : ℕ} :
    Measurable (fun p : α × (Fin n → α) => (Fin.cons p.1 p.2 : Fin (n+1) → α)) := by
  refine measurable_pi_lambda _ fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using measurable_fst
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp measurable_snd

/-- Total covariance bound for a `{0,1}`-vector of independent blocks with small resampling
effect. -/
theorem cov_bound (ν : Measure α) [IsProbabilityMeasure ν] :
    ∀ (n : ℕ) (f : (Fin n → α) → β → ℝ) (b : Fin n → β),
      (∀ v, Measurable fun x => f x v) → (∀ x v, 0 ≤ f x v ∧ f x v ≤ 1) →
      (∀ (i : Fin n) (x : Fin n → α) (a : α), ∑ v, |f x v - f (Function.update x i a) v| ≤ 2) →
      (∀ (i : Fin n) (x : Fin n → α) (a : α), ∑ v, |f x v - f (Function.update x i a) v| ≤
        2 * (f x (b i) + f (Function.update x i a) (b i))) →
      ∑ u, ∑ v, |∫ x, f x u * f x v ∂(Measure.pi fun _ => ν) -
          (∫ x, f x u ∂(Measure.pi fun _ => ν)) * ∫ x, f x v ∂(Measure.pi fun _ => ν)| ≤
        8 * ∑ i, ∫ x, f x (b i) ∂(Measure.pi fun _ => ν) := by
  intro n
  induction n with
  | zero =>
    intro f b _ _ _ _
    have : ∀ g : (Fin 0 → α) → ℝ, ∫ x, g x ∂(Measure.pi fun _ : Fin 0 => ν) = g default := by
      intro g
      have : g = fun _ => g default := by
        funext x; rw [Subsingleton.elim x default]
      rw [this]
      simp
    simp [this]
  | succ n ih =>
    intro f b hm h01 h2 hb
    set μ := Measure.pi (fun _ : Fin n => ν) with hμ
    have habs : ∀ x v, |f x v| ≤ 1 := fun x v => by
      rw [abs_of_nonneg (h01 x v).1]; exact (h01 x v).2
    have hmc : ∀ a v, Measurable fun y : Fin n → α => f (Fin.cons a y) v := fun a v =>
      (hm v).comp (meas_cons.comp measurable_prodMk_left)
    have intc : ∀ a v, Integrable (fun y => f (Fin.cons a y) v) μ := fun a v =>
      intb (hmc a v) 1 fun y => habs _ _
    set g : α → β → ℝ := fun a v => ∫ y, f (Fin.cons a y) v ∂μ with hg
    set P : α → β → β → ℝ := fun a u v => ∫ y, f (Fin.cons a y) u * f (Fin.cons a y) v ∂μ with hP
    have gm : ∀ v, Measurable fun a => g a v := by
      intro v
      have : StronglyMeasurable (Function.uncurry fun a y => f (Fin.cons a y) v) :=
        ((hm v).comp meas_cons).stronglyMeasurable
      exact this.integral_prod_right.measurable
    have Pm : ∀ u v, Measurable fun a => P a u v := by
      intro u v
      have : StronglyMeasurable
          (Function.uncurry fun a y => f (Fin.cons a y) u * f (Fin.cons a y) v) :=
        (((hm u).comp meas_cons).mul ((hm v).comp meas_cons)).stronglyMeasurable
      exact this.integral_prod_right.measurable
    have gabs : ∀ a v, |g a v| ≤ 1 := fun a v => abs_int_le 1 fun y => habs _ _
    have habs2 : ∀ x u v, |f x u * f x v| ≤ 1 := fun x u v => by
      rw [abs_mul]; exact mul_le_one₀ (habs _ _) (abs_nonneg _) (habs _ _)
    have Pabs : ∀ a u v, |P a u v| ≤ 1 := fun a u v => abs_int_le 1 fun y => habs2 _ _ _
    have ig : ∀ v, Integrable (fun a => g a v) ν := fun v => intb (gm v) 1 fun a => gabs a v
    have iP : ∀ u v, Integrable (fun a => P a u v) ν := fun u v =>
      intb (Pm u v) 1 fun a => Pabs a u v
    have e1 : ∀ v, ∫ x, f x v ∂(Measure.pi fun _ => ν) = ∫ a, g a v ∂ν := fun v =>
      split ν _ (hm v) 1 fun x => habs x v
    have e2 : ∀ u v, ∫ x, f x u * f x v ∂(Measure.pi fun _ => ν) = ∫ a, P a u v ∂ν := fun u v =>
      split ν _ ((hm u).mul (hm v)) 1 fun x => habs2 x u v
    set m : β → ℝ := fun v => ∫ a, g a v ∂ν with hmdef
    have mabs : ∀ v, |m v| ≤ 1 := fun v => abs_int_le 1 fun a => gabs a v
    set D : α → β → ℝ := fun a v => g a v - m v with hD
    have Dm : ∀ v, Measurable fun a => D a v := fun v => (gm v).sub_const _
    have Dabs : ∀ a v, |D a v| ≤ 2 := fun a v => by
      refine (abs_sub _ _).trans ?_
      linarith [gabs a v, mabs v]
    have DDabs : ∀ a u v, |D a u * D a v| ≤ 4 := fun a u v => by
      rw [abs_mul]
      have := mul_le_mul (Dabs a u) (Dabs a v) (abs_nonneg _) (by norm_num)
      linarith
    have iDD : ∀ u v, Integrable (fun a => D a u * D a v) ν := fun u v =>
      intb ((Dm u).mul (Dm v)) 4 fun a => DDabs a u v
    have iD : ∀ v, Integrable (fun a => D a v) ν := fun v => intb (Dm v) 2 fun a => Dabs a v
    have igg : ∀ u v, Integrable (fun a => g a u * g a v) ν := fun u v =>
      intb ((gm u).mul (gm v)) 1 fun a => by
        rw [abs_mul]; exact mul_le_one₀ (gabs _ _) (abs_nonneg _) (gabs _ _)
    have decomp : ∀ u v, ∫ x, f x u * f x v ∂(Measure.pi fun _ => ν) -
          (∫ x, f x u ∂(Measure.pi fun _ => ν)) * ∫ x, f x v ∂(Measure.pi fun _ => ν) =
        ∫ a, (P a u v - g a u * g a v) ∂ν + ∫ a, D a u * D a v ∂ν := by
      intro u v
      rw [e2, e1, e1]
      have : ∫ a, D a u * D a v ∂ν = ∫ a, g a u * g a v ∂ν - m u * m v := by
        have : (fun a => D a u * D a v) =
            fun a => g a u * g a v - m v * g a u - m u * g a v + m u * m v := by
          funext a; simp only [hD]; ring
        rw [this, integral_add, integral_sub, integral_sub, integral_const_mul, integral_const_mul,
          integral_const]
        · have a1 : ∫ a, g a u ∂ν = m u := rfl
          have a2 : ∫ a, g a v ∂ν = m v := rfl
          rw [a1, a2]
          simp
          ring
        · exact igg u v
        · exact (ig u).const_mul _
        · exact (igg u v).sub ((ig u).const_mul _)
        · exact (ig v).const_mul _
        · exact ((igg u v).sub ((ig u).const_mul _)).sub ((ig v).const_mul _)
        · exact integrable_const _
      rw [this, integral_sub (iP u v) (igg u v)]
      simp only [hmdef]
      ring
    -- first term: induction
    have iC : ∀ u v, Integrable (fun a => |P a u v - g a u * g a v|) ν := fun u v =>
      ((iP u v).sub (igg u v)).abs
    have T1 : ∑ u, ∑ v, |∫ a, (P a u v - g a u * g a v) ∂ν| ≤
        8 * ∑ i : Fin n, ∫ x, f x (b i.succ) ∂(Measure.pi fun _ => ν) := by
      have step : ∀ a, ∑ u, ∑ v, |P a u v - g a u * g a v| ≤ 8 * ∑ i : Fin n, g a (b i.succ) := by
        intro a
        refine ih (fun y v => f (Fin.cons a y) v) (fun i => b i.succ) (hmc a)
          (fun y v => h01 _ v) ?_ ?_
        · intro i y a'
          simp only [Fin.cons_update]
          exact h2 i.succ (Fin.cons a y) a'
        · intro i y a'
          simp only [Fin.cons_update]
          exact hb i.succ (Fin.cons a y) a'
      calc ∑ u, ∑ v, |∫ a, (P a u v - g a u * g a v) ∂ν|
          ≤ ∑ u, ∑ v, ∫ a, |P a u v - g a u * g a v| ∂ν :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => abs_integral_le_integral_abs
        _ = ∫ a, ∑ u, ∑ v, |P a u v - g a u * g a v| ∂ν := by
            rw [integral_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ => iC u v]
            exact Finset.sum_congr rfl fun u _ => (integral_finsetSum _ fun v _ => iC u v).symm
        _ ≤ ∫ a, 8 * ∑ i : Fin n, g a (b i.succ) ∂ν :=
            integral_mono (integrable_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ => iC u v)
              ((integrable_finsetSum _ fun i _ => ig _).const_mul 8) step
        _ = _ := by
            rw [integral_const_mul, integral_finsetSum _ fun i _ => ig _]
            simp only [e1]
    -- second term
    have T2 : ∑ u, ∑ v, |∫ a, D a u * D a v ∂ν| ≤
        8 * ∫ x, f x (b 0) ∂(Measure.pi fun _ => ν) := by
      rw [e1]
      change _ ≤ 8 * m (b 0)
      have gdiff : ∀ a a', ∑ v, |g a v - g a' v| ≤ 2 ∧
          ∑ v, |g a v - g a' v| ≤ 2 * (g a (b 0) + g a' (b 0)) := by
        intro a a'
        have up : ∀ y : Fin n → α,
            Function.update (Fin.cons a y : Fin (n+1) → α) 0 a' = Fin.cons a' y :=
          fun y => Fin.update_cons_zero _ _ _
        have id : ∀ v, Integrable (fun y => |f (Fin.cons a y) v - f (Fin.cons a' y) v|) μ :=
          fun v => ((intc a v).sub (intc a' v)).abs
        have le1 : ∑ v, |g a v - g a' v| ≤
            ∫ y, ∑ v, |f (Fin.cons a y) v - f (Fin.cons a' y) v| ∂μ := by
          rw [integral_finsetSum _ fun v _ => id v]
          refine Finset.sum_le_sum fun v _ => ?_
          simp only [hg]
          rw [← integral_sub (intc a v) (intc a' v)]
          exact abs_integral_le_integral_abs
        have isum := integrable_finsetSum (μ := μ) Finset.univ fun v _ => id v
        constructor
        · refine le1.trans ?_
          refine (integral_mono isum (integrable_const (2:ℝ)) fun y => ?_).trans (by simp)
          have := h2 0 (Fin.cons a y) a'
          rwa [up] at this
        · refine le1.trans ?_
          have i0 : Integrable (fun y => f (Fin.cons a y) (b 0) + f (Fin.cons a' y) (b 0)) μ :=
            (intc a (b 0)).add (intc a' (b 0))
          refine (integral_mono isum (i0.const_mul 2) fun y => ?_).trans (le_of_eq ?_)
          · have := hb 0 (Fin.cons a y) a'
            rwa [up] at this
          · rw [integral_const_mul, integral_add (intc a (b 0)) (intc a' (b 0))]
      have iabs : ∀ a v, Integrable (fun a' => |g a v - g a' v|) ν := fun a v =>
        ((integrable_const (g a v)).sub (ig v)).abs
      have Dle : ∀ a, ∑ v, |D a v| ≤ ∫ a', ∑ v, |g a v - g a' v| ∂ν := by
        intro a
        rw [integral_finsetSum _ fun v _ => iabs a v]
        refine Finset.sum_le_sum fun v _ => ?_
        have : D a v = ∫ a', (g a v - g a' v) ∂ν := by
          rw [integral_sub (integrable_const _) (ig v)]
          simp [hD, hmdef]
        rw [this]
        exact abs_integral_le_integral_abs
      have isumg : ∀ a, Integrable (fun a' => ∑ v, |g a v - g a' v|) ν := fun a =>
        integrable_finsetSum _ fun v _ => iabs a v
      have D2 : ∀ a, ∑ v, |D a v| ≤ 2 := fun a =>
        (Dle a).trans ((integral_mono (isumg a) (integrable_const (2:ℝ))
          fun a' => (gdiff a a').1).trans (by simp))
      have D4 : ∀ a, ∑ v, |D a v| ≤ 2 * g a (b 0) + 2 * m (b 0) := by
        intro a
        have i0 : Integrable (fun a' => 2 * g a (b 0) + 2 * g a' (b 0)) ν :=
          (integrable_const _).add ((ig (b 0)).const_mul 2)
        refine (Dle a).trans ((integral_mono (isumg a) i0 fun a' => ?_).trans (le_of_eq ?_))
        · have := (gdiff a a').2
          change ∑ v, |g a v - g a' v| ≤ 2 * g a (b 0) + 2 * g a' (b 0)
          linarith
        · rw [integral_add (integrable_const _) ((ig (b 0)).const_mul 2), integral_const,
            integral_const_mul]
          simp [hmdef]
      have iS : Integrable (fun a => ∑ v, |D a v|) ν :=
        integrable_finsetSum _ fun v _ => (iD v).abs
      have iA : ∀ u v, Integrable (fun a => |D a u * D a v|) ν := fun u v => (iDD u v).abs
      calc ∑ u, ∑ v, |∫ a, D a u * D a v ∂ν|
          ≤ ∑ u, ∑ v, ∫ a, |D a u * D a v| ∂ν :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => abs_integral_le_integral_abs
        _ = ∫ a, ∑ u, ∑ v, |D a u * D a v| ∂ν := by
            rw [integral_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ => iA u v]
            exact Finset.sum_congr rfl fun u _ => (integral_finsetSum _ fun v _ => iA u v).symm
        _ ≤ ∫ a, 2 * ∑ v, |D a v| ∂ν := by
            refine integral_mono (integrable_finsetSum _ fun u _ =>
              integrable_finsetSum _ fun v _ => iA u v) (iS.const_mul 2) fun a => ?_
            simp only [abs_mul]
            rw [← Finset.sum_mul_sum]
            exact mul_le_mul_of_nonneg_right (D2 a) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        _ ≤ 8 * m (b 0) := by
            have i0 : Integrable (fun a => 2 * g a (b 0) + 2 * m (b 0)) ν :=
              ((ig (b 0)).const_mul 2).add (integrable_const _)
            have := integral_mono iS i0 D4
            rw [integral_add ((ig (b 0)).const_mul 2) (integrable_const _),
              integral_const_mul, integral_const] at this
            have a1 : ∫ a, g a (b 0) ∂ν = m (b 0) := rfl
            rw [a1] at this
            simp only [probReal_univ, one_smul] at this
            rw [integral_const_mul]
            linarith
    rw [Fin.sum_univ_succ, mul_add]
    refine le_trans ?_ (add_le_add T2 T1)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [decomp, add_comm (|∫ a, D a u * D a v ∂ν|)]
    exact abs_add_le _ _

end StochMatchPoly.Dev.Cov
end

section
open Classical MeasureTheory

namespace StochMatchPoly.Dev.E7

open StochMatchPoly Dev.Com

variable {V : Type*} [Fintype V]

noncomputable def bern (p : ℝ) (h : 0 ≤ p ∧ p ≤ 1) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

lemma bern_prob (p : ℝ) (h : 0 ≤ p ∧ p ≤ 1) : IsProbabilityMeasure (bern p h) := by
  constructor
  rw [bern, Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
  simp only [measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h.1 (by linarith [h.2])]
  simp

lemma bern_true (p : ℝ) (h : 0 ≤ p ∧ p ≤ 1) : (bern p h) {true} = ENNReal.ofReal p := by
  simp [bern]

lemma bern_false (p : ℝ) (h : 0 ≤ p ∧ p ≤ 1) : (bern p h) {false} = ENNReal.ofReal (1 - p) := by
  simp [bern]

noncomputable def owner (e : Sym2 V) : V := (Quot.out e).1

lemma owner_mem (e : Sym2 V) : owner e ∈ e := Sym2.out_fst_mem e

variable (q : Sym2 V → ℝ) (E : Finset (Sym2 V)) (hq : ∀ e ∈ E, 0 ≤ q e ∧ q e ≤ 1)

noncomputable def qc (e : Sym2 V) : ℝ := if e ∈ E then q e else 0

include hq in
lemma qc_mem (e : Sym2 V) : 0 ≤ qc q E e ∧ qc q E e ≤ 1 := by
  unfold qc
  split_ifs with h
  · exact hq e h
  · norm_num

/-- The law of one copy of all edge bits. -/
noncomputable def bits : Measure (Sym2 V → Bool) :=
  Measure.pi fun e => bern (qc q E e) (qc_mem q E hq e)

instance : IsProbabilityMeasure (bits q E hq) := by
  have : ∀ e, IsProbabilityMeasure (bern (qc q E e) (qc_mem q E hq e)) := fun e => bern_prob _ _
  unfold bits; infer_instance

/-- The law of one block. -/
noncomputable def block : Measure (ℝ × (Sym2 V → Bool)) := unif.prod (bits q E hq)

instance : IsProbabilityMeasure (block q E hq) := by unfold block; infer_instance

noncomputable abbrev N (V : Type*) [Fintype V] := Fintype.card V
noncomputable abbrev σ : Fin (N V) ≃ V := (Fintype.equivFin V).symm

noncomputable def xiOf (x : Fin (N V) → ℝ × (Sym2 V → Bool)) : V → ℝ :=
  fun v => (x (σ.symm v)).1

noncomputable def bitOf (x : Fin (N V) → ℝ × (Sym2 V → Bool)) : Sym2 V → Bool :=
  fun e => (x (σ.symm (owner e))).2 e

noncomputable def graphOf (E : Finset (Sym2 V)) (c : Sym2 V → Bool) : Finset (Sym2 V) :=
  E.filter fun e => c e = true

lemma mp_select :
    MeasurePreserving (fun (d : Fin (N V) → Sym2 V → Bool) (e : Sym2 V) => d (σ.symm (owner e)) e)
      (Measure.pi fun _ => bits q E hq) (bits q E hq) := by
  have : ∀ e, IsProbabilityMeasure (bern (qc q E e) (qc_mem q E hq e)) := fun e => bern_prob _ _
  have hm : Measurable (fun (d : Fin (N V) → Sym2 V → Bool) (e : Sym2 V) =>
      d (σ.symm (owner e)) e) :=
    measurable_pi_lambda _ fun e => (measurable_pi_apply e).comp (measurable_pi_apply _)
  refine ⟨hm, ?_⟩
  unfold bits
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  set μ := fun e => bern (qc q E e) (qc_mem q E hq e) with hμ
  have : (fun (d : Fin (N V) → Sym2 V → Bool) (e : Sym2 V) => d (σ.symm (owner e)) e) ⁻¹'
      Set.univ.pi s = Set.univ.pi fun i => Set.univ.pi fun e =>
        if σ.symm (owner e) = i then s e else Set.univ := by
    ext d
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h i e
      split_ifs with hi
      · subst hi; exact h e
      · trivial
    · intro h e
      have := h (σ.symm (owner e)) e
      simpa using this
  rw [this, Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun e _ => ?_
  have : ∀ i, μ e (if σ.symm (owner e) = i then s e else Set.univ) =
      if σ.symm (owner e) = i then μ e (s e) else 1 := by
    intro i
    split_ifs
    · rfl
    · exact measure_univ
  simp only [this, Finset.prod_ite_eq, Finset.mem_univ, if_true]
  rfl

lemma mp_all :
    MeasurePreserving (fun x : Fin (N V) → ℝ × (Sym2 V → Bool) => (xiOf x, bitOf x))
      (Measure.pi fun _ => block q E hq) ((xiLaw V).prod (bits q E hq)) := by
  have h1 := measurePreserving_arrowProdEquivProdArrow ℝ (Sym2 V → Bool) (Fin (N V))
    (fun _ => unif) (fun _ => bits q E hq)
  have h2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : V => ℝ) (σ (V := V)))
      (Measure.pi fun _ : Fin (N V) => unif) (xiLaw V) := by
    rw [xiLaw_eq]
    exact measurePreserving_piCongrLeft (fun _ : V => unif) σ
  have h3 := (h2.prod (mp_select q E hq)).comp h1
  have e : (fun x : Fin (N V) → ℝ × (Sym2 V → Bool) => (xiOf x, bitOf x)) =
      (Prod.map (MeasurableEquiv.piCongrLeft (fun _ : V => ℝ) (σ (V := V)))
        (fun (d : Fin (N V) → Sym2 V → Bool) (e : Sym2 V) => d (σ.symm (owner e)) e)) ∘
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ (Sym2 V → Bool) (Fin (N V))) := by
    funext x
    refine Prod.ext ?_ rfl
    funext v
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : V => ℝ) (σ (V := V))
      (fun i => (x i).1) (σ.symm v)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  rw [e]
  exact h3

include hq in
lemma bits_filter (S : Finset (Sym2 V)) (hS : S ⊆ E) :
    (bits q E hq).real {c | graphOf E c = S} = edgeWeight q E S := by
  have : ∀ e, IsProbabilityMeasure (bern (qc q E e) (qc_mem q E hq e)) := fun e => bern_prob _ _
  have set : {c : Sym2 V → Bool | graphOf E c = S} =
      Set.univ.pi fun e => if e ∈ E then {decide (e ∈ S)} else Set.univ := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, graphOf]
    constructor
    · rintro h e
      split_ifs with he
      · rw [Set.mem_singleton_iff, ← h]
        simp [he]
      · trivial
    · intro h
      ext e
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨he, hc⟩
        have := h e
        rw [if_pos he, Set.mem_singleton_iff, hc] at this
        simpa using this.symm
      · intro he
        have := h e
        rw [if_pos (hS he), Set.mem_singleton_iff] at this
        exact ⟨hS he, by simp [this, he]⟩
  rw [measureReal_def, set, bits, Measure.pi_pi, ENNReal.toReal_prod]
  unfold edgeWeight
  have : ∀ e, ((bern (qc q E e) (qc_mem q E hq e))
        (if e ∈ E then {decide (e ∈ S)} else Set.univ)).toReal =
      if e ∈ E then (if e ∈ S then q e else 1 - q e) else 1 := by
    intro e
    by_cases he : e ∈ E
    · have hqe : qc q E e = q e := if_pos he
      rw [if_pos he, if_pos he]
      by_cases hs : e ∈ S
      · rw [if_pos hs, decide_eq_true hs, bern_true, hqe, ENNReal.toReal_ofReal (hq e he).1]
      · rw [if_neg hs, decide_eq_false hs, bern_false, hqe,
          ENNReal.toReal_ofReal (by linarith [(hq e he).2])]
    · rw [if_neg he, if_neg he, measure_univ, ENNReal.toReal_one]
  simp only [this]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- The expectation over realization and perturbation as an integral over the vertex blocks. -/
lemma transfer (g : Finset (Sym2 V) → (V → ℝ) → ℝ) (gm : ∀ S, Measurable (g S))
    (gb : ∀ S ξ, |g S ξ| ≤ 1) :
    pertExpect q E g = ∫ x, g (graphOf E (bitOf x)) (xiOf x)
      ∂(Measure.pi fun _ : Fin (N V) => block q E hq) := by
  set G : (V → ℝ) × (Sym2 V → Bool) → ℝ := fun p => g (graphOf E p.2) p.1 with hG
  have Gm : Measurable G := by
    refine measurable_from_prod_countable_left fun c => ?_
    show Measurable (g (graphOf E c))
    exact gm (graphOf E c)
  have Gi : Integrable G ((xiLaw V).prod (bits q E hq)) :=
    Integrable.of_bound Gm.aestronglyMeasurable 1 (ae_of_all _ fun p => gb _ _)
  have mp := mp_all q E hq
  have : ∫ x, g (graphOf E (bitOf x)) (xiOf x) ∂(Measure.pi fun _ : Fin (N V) => block q E hq) =
      ∫ p, G p ∂((xiLaw V).prod (bits q E hq)) := by
    conv_rhs => rw [← mp.map_eq]
    rw [integral_map mp.measurable.aemeasurable Gm.aestronglyMeasurable]
  rw [this, integral_prod_symm G Gi]
  have : ∀ c : Sym2 V → Bool, ∫ ξ, G (ξ, c) ∂(xiLaw V) =
      ∑ S ∈ E.powerset, Set.indicator {c | graphOf E c = S}
        (fun _ => ∫ ξ, g S ξ ∂(xiLaw V)) c := by
    intro c
    rw [Finset.sum_eq_single_of_mem (graphOf E c)
      (Finset.mem_powerset.2 (Finset.filter_subset _ _))]
    · rw [Set.indicator_of_mem (by rfl)]
    · intro S _ hS
      exact Set.indicator_of_notMem (s := {c | graphOf E c = S}) (fun h => hS (Eq.symm h)) _
  simp only [this]
  rw [integral_finsetSum]
  · unfold pertExpect
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [integral_indicator_const _ (Set.toFinite _).measurableSet,
      bits_filter q E hq S (Finset.mem_powerset.1 hS), smul_eq_mul]
  · intro S _
    exact (integrable_const _).indicator (Set.toFinite _).measurableSet

noncomputable def cvec (E : Finset (Sym2 V)) (θ : V → ℝ)
    (x : Fin (N V) → ℝ × (Sym2 V → Bool)) (v : V) : ℝ :=
  if v ∈ covered (chosen (graphOf E (bitOf x)) (θ + xiOf x)) then 1 else 0

include hq in
lemma meas_cvec (θ : V → ℝ) (v : V) : Measurable fun x => cvec E θ x v := by
  set base : (V → ℝ) × (Sym2 V → Bool) → ℝ := fun p =>
    if v ∈ covered (chosen (graphOf E p.2) (θ + p.1)) then (1:ℝ) else 0 with hb
  have bm : Measurable base := by
    refine measurable_from_prod_countable_left fun c => ?_
    exact meas_chosen_comp (graphOf E c) θ (fun M => if v ∈ covered M then (1:ℝ) else 0)
  have : (fun x => cvec E θ x v) = base ∘ fun x => (xiOf x, bitOf x) := rfl
  rw [this]
  exact bm.comp (mp_all q E hq).measurable

end StochMatchPoly.Dev.E7

namespace StochMatchPoly

open Dev.Com Dev.E7 in
theorem chk_eq_7 {V : Type*} [Fintype V] (G : SimpleGraph V) (q : Sym2 V → ℝ)
    (hq : ∀ e ∈ G.edgeFinset, 0 ≤ q e ∧ q e ≤ 1) (θ : V → ℝ) :
    ∑ u, ∑ v, |covθ q G.edgeFinset θ u v| ≤ 8 * ∑ i, mθ q G.edgeFinset θ i := by
  set E := G.edgeFinset with hE
  set μ := Measure.pi fun _ : Fin (N V) => block q E hq with hμ
  -- canonical coverage vector, defined for all weights
  set Sx : (Fin (N V) → ℝ × (Sym2 V → Bool)) → Finset (Sym2 V) :=
    fun x => graphOf E (bitOf x) with hSx
  set F : (Fin (N V) → ℝ × (Sym2 V → Bool)) → V → ℝ := cvec E θ with hF
  have Fm : ∀ v, Measurable fun x => F x v := fun v => meas_cvec q E hq θ v
  have F01 : ∀ x v, 0 ≤ F x v ∧ F x v ≤ 1 := by
    intro x v
    simp only [hF, cvec]
    split_ifs <;> norm_num
  -- agreement with the coverage indicator almost surely
  have gen : ∀ᵐ x ∂μ, IsGeneric (θ + xiOf x) := by
    have h := (measurePreserving_fst (μ := xiLaw V) (ν := bits q E hq)).comp (mp_all q E hq)
    exact h.quasiMeasurePreserving.ae (ae_generic θ)
  have agree : ∀ᵐ x ∂μ, ∀ v, coverIndicator (Sx x) (θ + xiOf x) v = F x v := by
    filter_upwards [gen] with x hx v
    exact ci_eq_chosen _ _ hx v
  have hm : ∀ v, mθ q E θ v = ∫ x, F x v ∂μ := by
    intro v
    unfold mθ
    rw [transfer q E hq _ (fun S => meas_ci S θ v) (fun S ξ => by
      rw [abs_of_nonneg (ci_nonneg _ _ _)]; exact ci_le_one _ _ _)]
    refine integral_congr_ae ?_
    filter_upwards [agree] with x hx
    exact hx v
  have hc : ∀ u v, covθ q E θ u v =
      ∫ x, F x u * F x v ∂μ - (∫ x, F x u ∂μ) * ∫ x, F x v ∂μ := by
    intro u v
    unfold covθ
    rw [hm, hm]
    congr 1
    rw [transfer q E hq (fun S ξ => coverIndicator S (θ + ξ) u * coverIndicator S (θ + ξ) v)
      (fun S => (meas_ci S θ u).mul (meas_ci S θ v)) (fun S ξ => by
      rw [abs_mul, abs_of_nonneg (ci_nonneg _ _ _), abs_of_nonneg (ci_nonneg _ _ _)]
      exact mul_le_one₀ (ci_le_one _ _ _) (ci_nonneg _ _ _) (ci_le_one _ _ _))]
    refine integral_congr_ae ?_
    filter_upwards [agree] with x hx
    exact congrArg₂ (· * ·) (hx u) (hx v)
  -- stability under resampling one block
  have stab : ∀ (i : Fin (N V)) (x : Fin (N V) → ℝ × (Sym2 V → Bool)) (a : ℝ × (Sym2 V → Bool)),
      ∑ v, |F x v - F (Function.update x i a) v| ≤ 2 ∧
      ∑ v, |F x v - F (Function.update x i a) v| ≤
        2 * (F x (σ i) + F (Function.update x i a) (σ i)) := by
    intro i x a
    set x' := Function.update x i a with hx'
    set j := σ i with hj
    set T := covered (chosen (Sx x) (θ + xiOf x)) with hT
    set T' := covered (chosen (Sx x') (θ + xiOf x')) with hT'
    have sum : ∑ v, |F x v - F x' v| = ((symmDiff T T').card : ℝ) := by
      have : ∀ v, |F x v - F x' v| = if v ∈ symmDiff T T' then (1:ℝ) else 0 := by
        intro v
        simp only [hF, cvec, Finset.mem_symmDiff]
        change |(if v ∈ T then (1:ℝ) else 0) - (if v ∈ T' then 1 else 0)| =
          if v ∈ T ∧ v ∉ T' ∨ v ∈ T' ∧ v ∉ T then 1 else 0
        by_cases h1 : v ∈ T <;> by_cases h2 : v ∈ T' <;> simp [h1, h2]
      simp only [this, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    have other : ∀ v, v ≠ j → x' (σ.symm v) = x (σ.symm v) := by
      intro v hv
      rw [hx', Function.update_of_ne]
      intro h
      apply hv
      rw [hj, ← h, Equiv.apply_symm_apply]
    have edgesub : ∀ y, Sx y ⊆ E := fun y => Finset.filter_subset _ _
    have gr : ∀ y, (SimpleGraph.fromEdgeSet (↑(Sx y) : Set (Sym2 V))).edgeFinset = Sx y := by
      intro y
      ext e
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet]
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      have := edgesub y h
      rw [hE, SimpleGraph.mem_edgeFinset] at this
      exact G.not_isDiag_of_mem_edgeSet this
    have adj : ∀ u v, u ≠ j → v ≠ j →
        ((SimpleGraph.fromEdgeSet (↑(Sx x) : Set (Sym2 V))).Adj u v ↔
          (SimpleGraph.fromEdgeSet (↑(Sx x') : Set (Sym2 V))).Adj u v) := by
      intro u v hu hv
      have ho : owner s(u, v) ≠ j := by
        rcases Sym2.mem_iff.1 (owner_mem s(u, v)) with h | h <;> rw [h] <;> assumption
      have b : bitOf x' s(u, v) = bitOf x s(u, v) := by
        unfold bitOf; rw [other _ ho]
      have : s(u, v) ∈ Sx x ↔ s(u, v) ∈ Sx x' := by
        simp only [hSx, graphOf, Finset.mem_filter, b]
      simp only [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, this]
    have wt : ∀ v, v ≠ j → (θ + xiOf x) v = (θ + xiOf x') v := by
      intro v hv
      simp only [Pi.add_apply, xiOf, other v hv]
    obtain ⟨ε, h1, h2⟩ := ((eventually_perturb (Sx x) (θ + xiOf x)).and
      (eventually_perturb (Sx x') (θ + xiOf x'))).exists
    have key := (lemma_3_2 (V := V)).2 (SimpleGraph.fromEdgeSet (↑(Sx x) : Set (Sym2 V)))
      (SimpleGraph.fromEdgeSet (↑(Sx x') : Set (Sym2 V)))
      (θ + xiOf x + ε • tb) (θ + xiOf x' + ε • tb) j T T' adj
      (fun v hv => by rw [Pi.add_apply, Pi.add_apply (θ + xiOf x'), wt v hv]) h1.1 h2.1
      (by convert h1.2; convert gr x) (by convert h2.2; convert gr x')
    have le2 : ((symmDiff T T').card : ℝ) ≤ 2 := by exact_mod_cast key.1
    rw [sum]
    refine ⟨le2, ?_⟩
    by_cases hTT : T = T'
    · rw [hTT, symmDiff_self]
      have a1 := (F01 x j).1
      have a2 := (F01 x' j).1
      simp only [Finset.bot_eq_empty, Finset.card_empty, Nat.cast_zero]
      linarith
    · have : 1 ≤ F x j + F x' j := by
        have a1 := (F01 x j).1
        have a2 := (F01 x' j).1
        rcases key.2 hTT with h | h
        · have : F x j = 1 := if_pos h
          linarith
        · have : F x' j = 1 := if_pos h
          linarith
      linarith
  have main := Dev.Cov.cov_bound (block q E hq) (N V) F (fun i => σ i) Fm F01
    (fun i x a => (stab i x a).1) (fun i x a => (stab i x a).2)
  simp only [hc, hm]
  refine main.trans (le_of_eq ?_)
  rw [← hμ, Equiv.sum_comp (σ (V := V)) (fun v => ∫ x, F x v ∂μ)]

end StochMatchPoly
end

theorem solution : type_of% @StochMatchPoly.chk_eq_7 := @StochMatchPoly.chk_eq_7
