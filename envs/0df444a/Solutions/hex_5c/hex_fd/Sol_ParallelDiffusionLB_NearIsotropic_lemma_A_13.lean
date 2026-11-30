-- Prove2me | solution 1 for ParallelDiffusionLB.NearIsotropic.lemma_A_13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:52:27.123238+00:00
-- url     : https://prove2.me/submissions/fc1f638d-7f17-4de9-9e19-db77ce939518

import Definitions.hex_a5.hex_1b.Def_ParallelDiffusionLB_NearIsotropic_Simulation

open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

namespace F8Sim
open ParallelDiffusionLB.NearIsotropic

variable {n : ℕ} {Θ : Fin n → Type*} [∀ j, Fintype (Θ j)] [∀ j, MeasurableSpace (Θ j)]
  [∀ j, MeasurableSingletonClass (Θ j)]
  (μ : (j : Fin n) → Measure (Θ j)) [∀ j, IsProbabilityMeasure (μ j)]

instance F8_sfx_prob (θ : (j : Fin n) → Θ j) (k : ℕ) (j : Fin n) :
    IsProbabilityMeasure (if j.val < k then Measure.dirac (θ j) else μ j) := by
  split_ifs <;> infer_instance

instance F8_sfx_prob' (θ : (j : Fin n) → Θ j) (k : ℕ) :
    IsProbabilityMeasure (suffixLaw μ θ k) := by
  unfold suffixLaw; infer_instance

theorem F8_pi_eq_bind (k : ℕ) :
    Measure.pi μ = (Measure.pi μ).bind (fun θ => suffixLaw μ θ k) := by
  apply Measure.pi_eq
  intro s hs
  rw [Measure.bind_apply (MeasurableSet.univ_pi hs) (measurable_of_countable _).aemeasurable]
  classical
  set cyl : Set ((j : Fin n) → Θ j) := Set.univ.pi (fun j => if j.val < k then s j else Set.univ)
  have key : ∀ θ, suffixLaw μ θ k (Set.univ.pi s) =
      cyl.indicator 1 θ * ∏ j, (if j.val < k then 1 else μ j (s j)) := by
    intro θ
    unfold suffixLaw
    rw [Measure.pi_pi]
    by_cases hθ : θ ∈ cyl
    · rw [Set.indicator_of_mem hθ, Pi.one_apply, one_mul]
      apply Finset.prod_congr rfl
      intro j _
      split_ifs with hj
      · have := hθ j (Set.mem_univ _); simp only [hj, if_true] at this
        rw [Measure.dirac_apply' _ (hs j), Set.indicator_of_mem this]; rfl
      · rfl
    · rw [Set.indicator_of_notMem hθ, zero_mul]
      simp only [cyl, Set.mem_univ_pi, not_forall] at hθ
      obtain ⟨j, hj⟩ := hθ
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      split_ifs at hj ⊢ with h
      · rw [Measure.dirac_apply' _ (hs j), Set.indicator_of_notMem hj]
      · exact absurd (Set.mem_univ _) hj
  simp_rw [key]
  rw [lintegral_mul_const _ (measurable_of_countable _), lintegral_indicator_one
    (MeasurableSet.univ_pi (fun j => by split_ifs; exacts [hs j, MeasurableSet.univ])),
    Measure.pi_pi, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  split_ifs <;> simp

/-- Off-support / prefix-mismatch points are null under the suffix law. -/
theorem F8_bad_null (θ : (j : Fin n) → Θ j) (hθ : PrefixInSupport μ θ n) (k : ℕ) :
    suffixLaw μ θ k {θ' | ¬ (PrefixInSupport μ θ' n ∧ PrefixEq k θ θ')} = 0 := by
  classical
  have hsub : {θ' : (j : Fin n) → Θ j | ¬ (PrefixInSupport μ θ' n ∧ PrefixEq k θ θ')} ⊆
      ⋃ j, Function.eval j ⁻¹' {x | ¬ ((j.val < k → x = θ j) ∧ 0 < μ j {x})} := by
    intro θ' h
    simp only [Set.mem_setOf_eq, PrefixInSupport, PrefixEq, not_and_or, not_forall] at h
    simp only [Set.mem_iUnion, Set.mem_preimage, Function.eval, Set.mem_setOf_eq]
    rcases h with ⟨j, _, hj⟩ | ⟨j, hj, hne⟩
    · exact ⟨j, fun h => hj h.2⟩
    · exact ⟨j, fun h => hne (h.1 hj).symm⟩
  refine measure_mono_null hsub (measure_iUnion_null fun j => ?_)
  unfold suffixLaw
  apply Measure.pi_eval_preimage_null
  split_ifs with hj
  · rw [Measure.dirac_apply' _ (Set.toFinite _).measurableSet, Set.indicator_of_notMem]
    simp only [Set.mem_setOf_eq, not_not]
    exact ⟨fun _ => trivial, hθ j j.isLt⟩
  · have : {x : Θ j | ¬ ((j.val < k → x = θ j) ∧ 0 < μ j {x})} ⊆ ⋃ x ∈ {x : Θ j | μ j {x} = 0}, {x} := by
      intro x hx
      simp only [Set.mem_setOf_eq, not_and_or] at hx
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_setOf_eq, exists_prop, exists_eq_right]
      rcases hx with h | h
      · exact absurd (fun h' => absurd h' hj) h
      · exact ⟨x, le_antisymm (not_lt.1 h) bot_le, rfl⟩
    refine measure_mono_null this ?_
    rw [measure_biUnion_null_iff (Set.to_countable _)]
    exact fun x hx => hx

theorem F8_support_ae : Measure.pi μ {θ | ¬ PrefixInSupport μ θ n} = 0 := by
  classical
  have hsub : {θ : (j : Fin n) → Θ j | ¬ PrefixInSupport μ θ n} ⊆
      ⋃ j, Function.eval j ⁻¹' {x | ¬ 0 < μ j {x}} := by
    intro θ h
    simp only [Set.mem_setOf_eq, PrefixInSupport, not_forall] at h
    obtain ⟨j, _, hj⟩ := h
    simp only [Set.mem_iUnion, Set.mem_preimage, Function.eval, Set.mem_setOf_eq]
    exact ⟨j, hj⟩
  refine measure_mono_null hsub (measure_iUnion_null fun j => ?_)
  apply Measure.pi_eval_preimage_null
  have : {x : Θ j | ¬ 0 < μ j {x}} ⊆ ⋃ x ∈ {x : Θ j | μ j {x} = 0}, {x} := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_setOf_eq, exists_prop, exists_eq_right]
    exact ⟨x, le_antisymm (not_lt.1 hx) bot_le, rfl⟩
  refine measure_mono_null this ?_
  rw [measure_biUnion_null_iff (Set.to_countable _)]
  exact fun x hx => hx


section Alg
variable {Q Ans Out Ω : Type*} [MeasurableSpace Q] [MeasurableSpace Ans] [MeasurableSpace Out]
  [MeasurableSpace Ω] {P R : ℕ}

theorem F8_run_congr (A : ParallelAlgorithm Q Ans Out Ω P R) (o o' : Fin R → Q → Ans) (ω : Ω) :
    ∀ r (h : r ≤ R), (∀ k : Fin R, k.val < r → o k = o' k) → A.run o ω r h = A.run o' ω r h := by
  intro r
  induction r with
  | zero => intro h _; funext i; exact i.elim0
  | succ r ih =>
    intro h hk
    rw [ParallelAlgorithm.run, ParallelAlgorithm.run, ih (by omega) (fun k hk' => hk k (by omega)),
      hk ⟨r, by omega⟩ (by simp)]

theorem F8_run_eq_of_agree (A : ParallelAlgorithm Q Ans Out Ω P R) (o o' : Fin R → Q → Ans) (ω : Ω)
    (hag : ∀ k : Fin R, ∀ p, o k (A.batch k (ω, A.run o' ω k.val (le_of_lt k.isLt)) p) =
      o' k (A.batch k (ω, A.run o' ω k.val (le_of_lt k.isLt)) p)) :
    ∀ r (h : r ≤ R), A.run o ω r h = A.run o' ω r h := by
  intro r
  induction r with
  | zero => intro h; funext i; exact i.elim0
  | succ r ih =>
    intro h
    rw [ParallelAlgorithm.run, ParallelAlgorithm.run, ih (by omega)]
    have hfun : (fun p => o ⟨r, by omega⟩ (A.batch ⟨r, by omega⟩ (ω, A.run o' ω r (by omega)) p)) =
        (fun p => o' ⟨r, by omega⟩ (A.batch ⟨r, by omega⟩ (ω, A.run o' ω r (by omega)) p)) := by
      funext p; exact hag ⟨r, by omega⟩ p
    simp only [hfun]

end Alg
end F8Sim

open ParallelDiffusionLB.NearIsotropic F8Sim

theorem solution (n P : ℕ) (hn : 1 ≤ n) (hP : 1 ≤ P)
    (Θ : Fin n → Type*) [∀ j, Fintype (Θ j)] [∀ j, MeasurableSpace (Θ j)]
    [∀ j, MeasurableSingletonClass (Θ j)]
    (μ : (j : Fin n) → Measure (Θ j)) [∀ j, IsProbabilityMeasure (μ j)]
    (Q Ans Out : Type*) [MeasurableSpace Q] [MeasurableSpace Ans] [MeasurableSpace Out] [MeasurableEq Ans] [MeasurableEq Out]
    (O : ((j : Fin n) → Θ j) → Q → Ans)
    (trunc : Fin n → ((j : Fin n) → Θ j) → Q → Ans)
    (hO : ∀ θ, PrefixInSupport μ θ n → Measurable (O θ))
    (ht : ∀ r θ, PrefixInSupport μ θ n → Measurable (trunc r θ))
    (δbatch : ℝ) (hδ : 0 ≤ δbatch)
    (hprefix : ∀ r : Fin n, ∀ θ θ', PrefixInSupport μ θ n →
      PrefixInSupport μ θ' n → PrefixEq (r.val+1) θ θ' → trunc r θ = trunc r θ')
    (hbatch : ∀ r : Fin n, ∀ θ : (j : Fin n) → Θ j,
      PrefixInSupport μ θ r.val → ∀ batch : Fin P → Q,
        (suffixLaw μ θ r.val).real {θ' | ∃ p, O θ' (batch p) ≠ trunc r θ' (batch p)} ≤ δbatch)
    (R : ℕ) (hR : R ≤ n) (Ω : Type*) [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (A : ParallelAlgorithm Q Ans Out Ω P R) :
    ((Measure.pi μ).prod ν).real {θω |
      A.transcript (fun _ => O θω.1) θω.2 ≠ progressiveTranscript A hR trunc θω} ≤ R * δbatch ∧
    ((Measure.pi μ).prod ν).real {θω |
      A.result (fun _ => O θω.1) θω.2 ≠ progressiveResult A hR trunc θω} ≤ R * δbatch ∧
    SupportedDependsOnPrefix μ R (progressiveTranscript A hR trunc) ∧
    SupportedDependsOnPrefix μ R (progressiveResult A hR trunc) := by
  classical
  set tr : Fin R → ((j : Fin n) → Θ j) → Q → Ans := fun r θ => trunc (Fin.castLE hR r) θ with htr
  set bt : Fin R → ((j : Fin n) → Θ j) → Ω → Fin P → Q := fun r θ ω =>
    A.batch r (ω, A.run (fun k => tr k θ) ω r.val (le_of_lt r.isLt)) with hbt
  set D : Fin R → Set (((j : Fin n) → Θ j) × Ω) := fun r =>
    {θω | ∃ p, O θω.1 (bt r θω.1 θω.2 p) ≠ tr r θω.1 (bt r θω.1 θω.2 p)} with hD
  -- prefix dependence of the truncated oracles
  have htrpre : ∀ (k : Fin R) (θ θ' : (j : Fin n) → Θ j), PrefixInSupport μ θ n →
      PrefixInSupport μ θ' n → PrefixEq (k.val + 1) θ θ' → tr k θ = tr k θ' := by
    intro k θ θ' h h' he
    exact hprefix (Fin.castLE hR k) θ θ' h h' he
  have hTsub : {θω : ((j : Fin n) → Θ j) × Ω |
      A.transcript (fun _ => O θω.1) θω.2 ≠ progressiveTranscript A hR trunc θω} ⊆ ⋃ r, D r := by
    intro θω h
    by_contra hc
    rw [Set.mem_iUnion] at hc
    apply h
    exact F8_run_eq_of_agree A _ _ θω.2 (fun k p => by
      by_contra hne; exact hc ⟨k, p, hne⟩) R le_rfl
  have hRsub : {θω : ((j : Fin n) → Θ j) × Ω |
      A.result (fun _ => O θω.1) θω.2 ≠ progressiveResult A hR trunc θω} ⊆
      {θω | A.transcript (fun _ => O θω.1) θω.2 ≠ progressiveTranscript A hR trunc θω} := by
    intro θω h heq
    apply h
    unfold ParallelAlgorithm.result progressiveResult
    rw [heq]
  -- the key per-round bound
  have hDr : ∀ r, ((Measure.pi μ).prod ν) (D r) ≤ ENNReal.ofReal δbatch := by
    intro r
    set Dθ : ((j : Fin n) → Θ j) → Set Ω := fun θ =>
      {ω | ∃ p, O θ (bt r θ ω p) ≠ tr r θ (bt r θ ω p)} with hDθ
    set G : Set (((j : Fin n) → Θ j) × Ω) :=
      ⋃ θ ∈ (Finset.univ.filter (fun θ => PrefixInSupport μ θ n)), ({θ} : Set _) ×ˢ Dθ θ with hG
    have hDθm : ∀ θ, PrefixInSupport μ θ n → MeasurableSet (Dθ θ) := by
      intro θ hθ
      have hb : Measurable (bt r θ) := (A.batch_measurable r).comp
        (measurable_id.prodMk (A.run_measurable _ (fun k => ht _ θ hθ) _ _))
      have : Dθ θ = ⋃ p, {ω | O θ (bt r θ ω p) = tr r θ (bt r θ ω p)}ᶜ := by
        ext ω; simp [hDθ]
      rw [this]
      exact MeasurableSet.iUnion fun p => (measurableSet_eq_fun
        ((hO θ hθ).comp ((measurable_pi_apply p).comp hb))
        ((ht _ θ hθ).comp ((measurable_pi_apply p).comp hb))).compl
    have hGm : MeasurableSet G := by
      refine Finset.measurableSet_biUnion _ fun θ hθ => ?_
      exact (measurableSet_singleton θ).prod (hDθm θ (Finset.mem_filter.1 hθ).2)
    have hsubG : D r ⊆ G ∪ ({θ | ¬ PrefixInSupport μ θ n} ×ˢ Set.univ) := by
      rintro ⟨θ, ω⟩ h
      by_cases hθ : PrefixInSupport μ θ n
      · left
        simp only [hG, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨θ, hθ, rfl, h⟩
      · right; exact ⟨hθ, trivial⟩
    have hnull : ((Measure.pi μ).prod ν) ({θ | ¬ PrefixInSupport μ θ n} ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod, F8_support_ae μ, zero_mul]
    have hGb : ((Measure.pi μ).prod ν) G ≤ ENNReal.ofReal δbatch := by
      rw [Measure.prod_apply_symm hGm]
      calc ∫⁻ ω, Measure.pi μ ((fun θ => (θ, ω)) ⁻¹' G) ∂ν ≤ ∫⁻ _ω, ENNReal.ofReal δbatch ∂ν := by
            refine lintegral_mono fun ω => ?_
            set Eω : Set ((j : Fin n) → Θ j) := {θ | ∃ p, O θ (bt r θ ω p) ≠ tr r θ (bt r θ ω p)}
            have hsub1 : (fun θ => (θ, ω)) ⁻¹' G ⊆ Eω := by
              intro θ hθ
              simp only [Set.mem_preimage, hG, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
                true_and, Set.mem_prod, Set.mem_singleton_iff] at hθ
              obtain ⟨θ0, _, rfl, h2⟩ := hθ
              exact h2
            refine (measure_mono hsub1).trans ?_
            rw [F8_pi_eq_bind μ r.val, Measure.bind_apply (Set.toFinite _).measurableSet
              (measurable_of_countable _).aemeasurable]
            calc ∫⁻ θ, suffixLaw μ θ r.val Eω ∂Measure.pi μ
                ≤ ∫⁻ _θ, ENNReal.ofReal δbatch ∂Measure.pi μ := by
                  refine lintegral_mono_ae ?_
                  have hae : ∀ᵐ θ ∂Measure.pi μ, PrefixInSupport μ θ n :=
                    ae_iff.2 (F8_support_ae μ)
                  filter_upwards [hae] with θ hθ
                  set F : Set ((j : Fin n) → Θ j) :=
                    {θ' | ∃ p, O θ' (bt r θ ω p) ≠ trunc (Fin.castLE hR r) θ' (bt r θ ω p)}
                  have hsub2 : Eω ⊆ {θ' | ¬ (PrefixInSupport μ θ' n ∧ PrefixEq r.val θ θ')} ∪ F := by
                    intro θ' h'
                    by_cases hg : PrefixInSupport μ θ' n ∧ PrefixEq r.val θ θ'
                    · right
                      have hbeq : bt r θ' ω = bt r θ ω := by
                        simp only [hbt]
                        rw [F8_run_congr A _ (fun k => tr k θ) ω r.val (le_of_lt r.isLt)
                          (fun k hk => htrpre k θ' θ hg.1 hθ (fun j hj => (hg.2 j (by omega)).symm))]
                      simp only [Eω, Set.mem_setOf_eq] at h'
                      rw [hbeq] at h'
                      exact h'
                    · left; exact hg
                  refine (measure_mono hsub2).trans ((measure_union_le _ _).trans ?_)
                  rw [F8_bad_null μ θ hθ, zero_add]
                  have hF := hbatch (Fin.castLE hR r) θ (fun j _ => hθ j j.isLt) (bt r θ ω)
                  rw [← ENNReal.ofReal_toReal (measure_ne_top (suffixLaw μ θ r.val) F)]
                  exact ENNReal.ofReal_le_ofReal hF
              _ = ENNReal.ofReal δbatch := by simp
        _ = ENNReal.ofReal δbatch := by simp
    calc ((Measure.pi μ).prod ν) (D r) ≤ ((Measure.pi μ).prod ν)
          (G ∪ ({θ | ¬ PrefixInSupport μ θ n} ×ˢ Set.univ)) := measure_mono hsubG
      _ ≤ _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal δbatch := by rw [hnull, add_zero]; exact hGb
  have hT : ((Measure.pi μ).prod ν) {θω : ((j : Fin n) → Θ j) × Ω |
      A.transcript (fun _ => O θω.1) θω.2 ≠ progressiveTranscript A hR trunc θω} ≤
      ENNReal.ofReal (R * δbatch) := by
    calc _ ≤ ((Measure.pi μ).prod ν) (⋃ r, D r) := measure_mono hTsub
      _ ≤ ∑ r, ((Measure.pi μ).prod ν) (D r) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _r : Fin R, ENNReal.ofReal δbatch := Finset.sum_le_sum fun r _ => hDr r
      _ = ENNReal.ofReal (R * δbatch) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hRδ : 0 ≤ (R : ℝ) * δbatch := mul_nonneg (Nat.cast_nonneg _) hδ
  have hdep : SupportedDependsOnPrefix μ R (progressiveTranscript A hR trunc) := by
    intro θ θ' ω hθ hθ' he
    unfold progressiveTranscript
    have : (fun r : Fin R => trunc (Fin.castLE hR r) θ) = (fun r => trunc (Fin.castLE hR r) θ') := by
      funext r
      exact hprefix (Fin.castLE hR r) θ θ' hθ hθ' (fun j hj => he j (by simp at hj; omega))
    simp only [this]
  refine ⟨ENNReal.toReal_le_of_le_ofReal hRδ hT,
    ENNReal.toReal_le_of_le_ofReal hRδ ((measure_mono hRsub).trans hT), hdep, ?_⟩
  intro θ θ' ω hθ hθ' he
  unfold progressiveResult
  simp only
  rw [hdep θ θ' ω hθ hθ' he]
