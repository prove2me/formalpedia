-- Prove2me | solution 1 for ParallelDiffusionLB.NearIsotropic.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:12:32.949831+00:00
-- url     : https://prove2.me/submissions/5cc0f6f0-13b8-402e-8196-c8e0575029a9

import Theorems.hex_c7.hex_5e.Thm_ParallelDiffusionLB_NearIsotropic_infra_uniform_laws
import Theorems.hex_e7.hex_59.Thm_ParallelDiffusionLB_NearIsotropic_infra_targetLaw_product
import Theorems.hex_75.hex_c5.Thm_ParallelDiffusionLB_NearIsotropic_infra_layout_join
import Definitions.hex_a5.hex_1b.Def_ParallelDiffusionLB_NearIsotropic_Simulation
import Definitions.hex_a7.hex_7c.Def_PolySampIso_Divergences
import Theorems.hex_ad.hex_30.Thm_ParallelDiffusionLB_NearIsotropic_lemma_A_1
import Theorems.hex_2c.hex_01.Thm_ParallelDiffusionLB_NearIsotropic_lemma_A_2
import Theorems.hex_f3.hex_06.Thm_ParallelDiffusionLB_NearIsotropic_lemma_A_7
import Theorems.hex_f8.hex_5d.Thm_ParallelDiffusionLB_NearIsotropic_lemma_A_9
import Theorems.hex_51.hex_87.Thm_ParallelDiffusionLB_NearIsotropic_lemma_A_14
import Theorems.hex_9d.hex_c1.Thm_ParallelDiffusionLB_NearIsotropic_infra_logLikelihood_coord
import Theorems.hex_82.hex_fa.Thm_ParallelDiffusionLB_NearIsotropic_infra_informationLevel_pos_lip
import Theorems.hex_95.hex_e2.Thm_ParallelDiffusionLB_NearIsotropic_infra_oracle_measurable
set_option linter.style.haveILetI false
open MeasureTheory ProbabilityTheory ParallelDiffusionLB.NearIsotropic
open scoped ENNReal

noncomputable section

lemma F15_uf_apply {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (T : Finset α) (A : Set α) [DecidablePred (· ∈ A)] :
    (uniformFinset T).real A = ((T.filter (· ∈ A)).card : ℝ) / T.card := by
  classical
  unfold uniformFinset
  rw [measureReal_def, Measure.smul_apply, Measure.coe_finset_sum, Finset.sum_apply]
  simp only [Measure.dirac_apply, smul_eq_mul]
  rw [Finset.sum_indicator_eq_sum_filter (s := T) (f := fun _ => (1 : α → ℝ≥0∞)) (fun _ => A) (fun x => x)]
  simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp [div_eq_inv_mul]

lemma F15_uf_isProb {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (T : Finset α) (hT : T.Nonempty) : IsProbabilityMeasure (uniformFinset T) := by
  constructor
  unfold uniformFinset
  rw [Measure.smul_apply, Measure.coe_finset_sum, Finset.sum_apply]
  simp only [measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
  have : (T.card : ℝ≥0∞) ≠ 0 := by simpa using hT.card_pos.ne'
  exact ENNReal.inv_mul_cancel this (by simp)

lemma F15_uf_prod {α Ω : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace Ω] (T : Finset α) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (W : Set (α × Ω)) :
    ((uniformFinset T).prod ν).real W = (T.card : ℝ)⁻¹ * ∑ S ∈ T, ν.real (Prod.mk S ⁻¹' W) := by
  classical
  have key : ∀ U : Finset α, ((∑ S ∈ U, Measure.dirac S).prod ν) W = ∑ S ∈ U, ν (Prod.mk S ⁻¹' W) := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | insert a U ha ih =>
      rw [Finset.sum_insert ha, Measure.add_prod, Measure.add_apply, ih, Finset.sum_insert ha,
        Measure.dirac_prod, (measurableEmbedding_prodMk_left a).map_apply]
  unfold uniformFinset
  rw [measureReal_def, Measure.prod_smul_left, Measure.smul_apply, key, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  simp [measureReal_def]

lemma F15_tv_ge {α : Type*} [MeasurableSpace α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (B : Set α) (hB : MeasurableSet B) :
    ν.real B - μ.real B ≤ PolySampIso.tvDist μ ν := by
  unfold PolySampIso.tvDist
  have hbdd : BddAbove (Set.range fun B : {B : Set α // MeasurableSet B} => |μ.real B.1 - ν.real B.1|) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨B, rfl⟩
    have h1 := measureReal_le_one (μ := μ) (s := B.1)
    have h2 := measureReal_le_one (μ := ν) (s := B.1)
    have h3 := measureReal_nonneg (μ := μ) (s := B.1)
    have h4 := measureReal_nonneg (μ := ν) (s := B.1)
    rw [abs_le]; constructor <;> linarith
  refine le_trans ?_ (le_ciSup hbdd ⟨B, hB⟩)
  rw [abs_sub_comm]; exact le_abs_self _

lemma F15_tv_le_one {α : Type*} [MeasurableSpace α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : PolySampIso.tvDist μ ν ≤ 1 := by
  unfold PolySampIso.tvDist
  haveI : Nonempty {B : Set α // MeasurableSet B} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  refine ciSup_le fun B => ?_
  have h1 := measureReal_le_one (μ := μ) (s := B.1)
  have h2 := measureReal_le_one (μ := ν) (s := B.1)
  have h3 := measureReal_nonneg (μ := μ) (s := B.1)
  have h4 := measureReal_nonneg (μ := ν) (s := B.1)
  rw [abs_le]; constructor <;> linarith


lemma F15_comb_eq {ι α X : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (t : ι → Finset α) (i : ι) (h : (ι → α) → X) (hh : ∀ S s, h (Function.update S i s) = h S)
    (P : X → α → Prop) [∀ x a, Decidable (P x a)] :
    (t i).card * ((Fintype.piFinset t).filter (fun S => P (h S) (S i))).card =
      ∑ S ∈ Fintype.piFinset t, ((t i).filter (P (h S))).card := by
  set T := Fintype.piFinset t
  have e1 : ∑ S ∈ T, ((t i).filter (P (h S))).card =
      ∑ p ∈ T ×ˢ (t i), (if P (h (Function.update p.1 i p.2)) p.2 then 1 else 0) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hh]
  have e2 : ∑ p ∈ T ×ˢ (t i), (if P (h (Function.update p.1 i p.2)) p.2 then 1 else 0) =
      ∑ p ∈ T ×ˢ (t i), (if P (h p.1) (p.1 i) then 1 else 0) := by
    refine Finset.sum_nbij' (fun p => (Function.update p.1 i p.2, p.1 i))
      (fun p => (Function.update p.1 i p.2, p.1 i)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, T, Fintype.mem_piFinset] at hp ⊢
      refine ⟨fun j => ?_, hp.1 i⟩
      by_cases hj : j = i
      · subst hj; simpa using hp.2
      · simpa [Function.update_of_ne hj] using hp.1 j
    · intro p hp
      simp only [Finset.mem_product, T, Fintype.mem_piFinset] at hp ⊢
      refine ⟨fun j => ?_, hp.1 i⟩
      by_cases hj : j = i
      · subst hj; simpa using hp.2
      · simpa [Function.update_of_ne hj] using hp.1 j
    · intro p _; simp
    · intro p _; simp
    · intro p _; simp
  rw [e1, e2, Finset.sum_product, Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

lemma F15_comb {ι α X : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (t : ι → Finset α) (i : ι) (h : (ι → α) → X) (hh : ∀ S s, h (Function.update S i s) = h S)
    (P : X → α → Prop) [∀ x a, Decidable (P x a)] (M : ℝ)
    (hM : ∀ x, (((t i).filter (P x)).card : ℝ) ≤ M * (t i).card) (hti : (t i).Nonempty) :
    (((Fintype.piFinset t).filter (fun S => P (h S) (S i))).card : ℝ) ≤
      M * (Fintype.piFinset t).card := by
  have e := F15_comb_eq t i h hh P
  have hpos : (0 : ℝ) < (t i).card := by exact_mod_cast hti.card_pos
  have : ((t i).card : ℝ) * ((Fintype.piFinset t).filter (fun S => P (h S) (S i))).card ≤
      (t i).card * (M * (Fintype.piFinset t).card) := by
    rw [← Nat.cast_mul, e, Nat.cast_sum]
    calc ∑ S ∈ Fintype.piFinset t, (((t i).filter (P (h S))).card : ℝ)
        ≤ ∑ S ∈ Fintype.piFinset t, M * (t i).card := Finset.sum_le_sum fun S _ => hM _
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  exact le_of_mul_le_mul_left this hpos

lemma F15_codePrior_prob {m : ℕ} (S : Finset (Cube m)) (hS : S.Nonempty) :
    IsProbabilityMeasure (codePrior S) := by
  haveI := F15_uf_isProb S hS
  unfold codePrior
  exact Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

lemma F15_smoothLaw_prob {d : ℕ} (μ : Measure (E d)) [IsProbabilityMeasure μ] (τ : ℝ) :
    IsProbabilityMeasure (smoothLaw μ τ) := by
  unfold smoothLaw
  exact Measure.isProbabilityMeasure_map (by fun_prop)

lemma F15_blockLaw_prob {m : ℕ} (S : Finset (Cube m)) (hS : S.Nonempty) (τ : ℝ) :
    IsProbabilityMeasure (blockLaw S τ) := by
  haveI := F15_codePrior_prob S hS
  exact F15_smoothLaw_prob _ _

lemma F15_nullLaw_prob (m : ℕ) (τ : ℝ) : IsProbabilityMeasure (nullLaw m τ) := by
  haveI : IsProbabilityMeasure (cubePrior m) := by
    haveI := F15_uf_isProb (Finset.univ : Finset (Cube m)) Finset.univ_nonempty
    unfold cubePrior
    exact Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  exact F15_smoothLaw_prob _ _

/-- probability of a block event under the product target -/
lemma F15_target_block (L : Layout) (S : L.Books) (hS : L.booksValid S) (τ : ℝ) (j : Fin L.B)
    (A : Set (E L.m)) (hA : MeasurableSet A) :
    (L.targetLaw S τ).real {x | L.block x j ∈ A} = (blockLaw (S j) τ).real A := by
  haveI := fun j => F15_blockLaw_prob (S j) (hS j) τ
  haveI := F15_nullLaw_prob L.pad τ
  obtain ⟨hbj, -, -, -, -, -, hcont, hbc, -⟩ := infra_layout_join L
  rw [infra_targetLaw_product]
  have hmeasA : MeasurableSet {x : E L.d | L.block x j ∈ A} := (hbc j).measurable hA
  rw [measureReal_def, Measure.map_apply hcont.measurable hmeasA]
  have : (fun p : (Fin L.B → E L.m) × E L.pad => L.join p.1 p.2) ⁻¹' {x | L.block x j ∈ A} =
      (Function.eval j ⁻¹' A) ×ˢ Set.univ := by
    ext p; simp [hbj]
  rw [this, Measure.prod_prod, measure_univ, mul_one,
    (measurePreserving_eval (fun j => blockLaw (S j) τ) j).measure_preimage hA.nullMeasurableSet]
  rfl

/-- the per-algorithm averaged bound: average of (1 - tv) over the instance support -/
lemma F15_avg.{u} (L : Layout) (n : Fin L.B → ℕ) (P : ℕ) (γ ε ρ ζ e₀ β : ℝ)
    (hn : L.sizesValid n)
    (hmeas : ∀ S : L.Books, L.booksValid S → Measurable (L.oracle γ ε ρ S) ∧
      (∀ r, Measurable (L.truncated γ ε ρ S r)) ∧
      ∀ T : Finset (Cube L.m), T.Nonempty → MeasurableSet (recognizingEvent L.B ε ρ γ T))
    (haccept : ∀ j (T : Finset (Cube L.m)), T.card = n j →
      1 - ζ ≤ (blockLaw T γ).real (recognizingEvent L.B ε ρ γ T))
    (hblind : ∀ j x, (codebookLaw L.m (n j)).real {T | x ∈ recognizingEvent L.B ε ρ γ T} ≤ e₀)
    (R : ℕ) (hR : R < L.B) (Ω : Type u) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (A : ParallelAlgorithm (Query L.d) (E L.d) (E L.d) Ω P R)
    (hneq : ((L.instanceLaw n).prod ν).real {Sω | A.result (fun _ => L.oracle γ ε ρ Sω.1) Sω.2 ≠
        progressiveResult A (Nat.le_of_lt hR) (fun r S => L.truncated γ ε ρ S (r.val+1)) Sω} ≤ β)
    (hdep : DependsOnPrefix R (progressiveResult A (Nat.le_of_lt hR)
        (fun (r : Fin L.B) (S : L.Books) => L.truncated γ ε ρ S (r.val+1)))) :
    ∑ S ∈ Fintype.piFinset (fun j => (Finset.univ : Finset (Cube L.m)).powersetCard (n j)),
      (1 - PolySampIso.tvDist (A.outputLaw ν (L.oracle γ ε ρ S)) (L.targetLaw S γ)) ≤
      ((Fintype.piFinset (fun j => (Finset.univ : Finset (Cube L.m)).powersetCard (n j))).card : ℝ) *
        (ζ + β + e₀) := by
  classical
  set t : Fin L.B → Finset (Finset (Cube L.m)) := fun j => (Finset.univ : Finset (Cube L.m)).powersetCard (n j)
    with ht
  set T := Fintype.piFinset t with hT
  have hInst : L.instanceLaw n = uniformFinset T := (infra_uniform_laws L (fun _ => ∅) n 0 ∅).2.2.2
  have hTmem : ∀ S ∈ T, ∀ j, (S j).card = n j := by
    intro S hS j
    have := (Fintype.mem_piFinset.1 hS) j
    exact (Finset.mem_powersetCard.1 this).2
  have hTvalid : ∀ S ∈ T, L.booksValid S := by
    intro S hS j
    rw [← Finset.card_pos, hTmem S hS j]; exact (hn j).1
  have htne : ∀ j, (t j).Nonempty := by
    intro j; rw [ht, Finset.powersetCard_nonempty]; simpa [Cube] using (hn j).2
  obtain ⟨hbj, -, -, -, -, -, hcont, hbc, -⟩ := infra_layout_join L
  set R' : Fin L.B := ⟨R, hR⟩ with hR'
  set trunc := fun (r : Fin L.B) (S : L.Books) => L.truncated γ ε ρ S (r.val+1) with htrunc
  set f : L.Books → Ω → E L.m := fun S ω =>
    L.block (progressiveResult A (Nat.le_of_lt hR) trunc (S, ω)) R' with hf
  -- per instance bound
  have hper : ∀ S ∈ T, 1 - PolySampIso.tvDist (A.outputLaw ν (L.oracle γ ε ρ S)) (L.targetLaw S γ) ≤
      ζ + ν.real {ω | A.result (fun _ => L.oracle γ ε ρ S) ω ∈ {x | L.block x R' ∈
        recognizingEvent L.B ε ρ γ (S R')}} := by
    intro S hS
    have hv := hTvalid S hS
    obtain ⟨hmo, -, hmE⟩ := hmeas S hv
    have hres : Measurable (A.result (fun _ => L.oracle γ ε ρ S)) :=
      A.result_measurable _ (fun _ => hmo)
    haveI : IsProbabilityMeasure (A.outputLaw ν (L.oracle γ ε ρ S)) :=
      Measure.isProbabilityMeasure_map hres.aemeasurable
    haveI : IsProbabilityMeasure (L.targetLaw S γ) := by
      haveI := fun j => F15_blockLaw_prob (S j) (hv j) γ
      haveI := F15_nullLaw_prob L.pad γ
      rw [infra_targetLaw_product]
      exact Measure.isProbabilityMeasure_map hcont.measurable.aemeasurable
    have hDm : MeasurableSet {x : E L.d | L.block x R' ∈ recognizingEvent L.B ε ρ γ (S R')} :=
      (hbc R').measurable (hmE _ (hv R'))
    have h1 := F15_tv_ge (A.outputLaw ν (L.oracle γ ε ρ S)) (L.targetLaw S γ) _ hDm
    rw [F15_target_block L S hv γ R' _ (hmE _ (hv R'))] at h1
    have h2 := haccept R' (S R') (hTmem S hS R')
    have h3 : (A.outputLaw ν (L.oracle γ ε ρ S)).real {x | L.block x R' ∈
        recognizingEvent L.B ε ρ γ (S R')} = ν.real {ω | A.result (fun _ => L.oracle γ ε ρ S) ω ∈
        {x | L.block x R' ∈ recognizingEvent L.B ε ρ γ (S R')}} := by
      unfold ParallelAlgorithm.outputLaw
      rw [measureReal_def, Measure.map_apply hres hDm]; rfl
    rw [h3] at h1
    linarith
  have hsum1 := Finset.sum_le_sum hper
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum1
  -- the sum of the Q(D) terms
  set W : Set (L.Books × Ω) := {Sω | A.result (fun _ => L.oracle γ ε ρ Sω.1) Sω.2 ∈
      {x | L.block x R' ∈ recognizingEvent L.B ε ρ γ (Sω.1 R')}} with hW
  set Neq : Set (L.Books × Ω) := {Sω | A.result (fun _ => L.oracle γ ε ρ Sω.1) Sω.2 ≠
        progressiveResult A (Nat.le_of_lt hR) trunc Sω} with hNeq
  set V : Set (L.Books × Ω) := {Sω | f Sω.1 Sω.2 ∈ recognizingEvent L.B ε ρ γ (Sω.1 R')} with hV
  have hWsub : W ⊆ Neq ∪ V := by
    intro Sω hSω
    by_cases h : A.result (fun _ => L.oracle γ ε ρ Sω.1) Sω.2 = progressiveResult A (Nat.le_of_lt hR) trunc Sω
    · right
      simp only [hW, Set.mem_setOf_eq] at hSω
      simp only [hV, hf, Set.mem_setOf_eq]
      rw [← h]; exact hSω
    · left; exact h
  have hTcard : (0 : ℝ) < T.card := by
    have : T.Nonempty := Fintype.piFinset_nonempty.2 htne
    exact_mod_cast this.card_pos
  have hWsum : ∑ S ∈ T, ν.real {ω | A.result (fun _ => L.oracle γ ε ρ S) ω ∈ {x | L.block x R' ∈
        recognizingEvent L.B ε ρ γ (S R')}} = T.card * ((L.instanceLaw n).prod ν).real W := by
    rw [hInst, F15_uf_prod]
    field_simp
    rfl
  have hVbound : ((L.instanceLaw n).prod ν).real V ≤ e₀ := by
    rw [hInst, F15_uf_prod]
    have hfm : ∀ S ∈ T, Measurable (f S) := by
      intro S hS
      obtain ⟨-, hmt, -⟩ := hmeas S (hTvalid S hS)
      have : Measurable (A.result (fun r => trunc (Fin.castLE (Nat.le_of_lt hR) r) S)) :=
        A.result_measurable _ (fun r => hmt _)
      exact (hbc R').measurable.comp this
    have hVm : ∀ S ∈ T, MeasurableSet (Prod.mk S ⁻¹' V) := by
      intro S hS
      exact hfm S hS ((hmeas S (hTvalid S hS)).2.2 _ (hTvalid S hS R'))
    have hint : ∑ S ∈ T, ν.real (Prod.mk S ⁻¹' V) =
        ∫ ω, ∑ S ∈ T, (Prod.mk S ⁻¹' V).indicator (fun _ => (1 : ℝ)) ω ∂ν := by
      rw [integral_finset_sum]
      · refine Finset.sum_congr rfl fun S hS => ?_
        exact (integral_indicator_one (hVm S hS)).symm
      · intro S hS
        exact (integrable_const (1 : ℝ)).indicator (hVm S hS)
    have hpt : ∀ ω, ∑ S ∈ T, (Prod.mk S ⁻¹' V).indicator (fun _ => (1 : ℝ)) ω ≤ e₀ * T.card := by
      intro ω
      have hcount : ∑ S ∈ T, (Prod.mk S ⁻¹' V).indicator (fun _ => (1 : ℝ)) ω =
          ((T.filter (fun S => f S ω ∈ recognizingEvent L.B ε ρ γ (S R'))).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases h : f S ω ∈ recognizingEvent L.B ε ρ γ (S R')
        · rw [Set.indicator_of_mem (by simpa [hV] using h)]; simp [h]
        · rw [Set.indicator_of_notMem (by simpa [hV] using h)]; simp [h]
      rw [hcount]
      refine F15_comb t R' (fun S => f S ω) ?_ (fun x s => x ∈ recognizingEvent L.B ε ρ γ s) e₀ ?_ (htne R')
      · intro S s
        simp only [hf]
        have := hdep (Function.update S R' s) S ω (by
          intro j hj
          have hne : j ≠ R' := by intro h; rw [h] at hj; simp [hR'] at hj
          simp [Function.update_of_ne hne])
        exact congrArg (fun x => L.block x R') this
      · intro x
        have hb := hblind R' x
        unfold codebookLaw at hb
        rw [F15_uf_apply] at hb
        have hpos : (0 : ℝ) < (t R').card := by exact_mod_cast (htne R').card_pos
        rw [div_le_iff₀ hpos] at hb
        simpa [ht] using hb
    rw [hint]
    have hle : ∫ ω, ∑ S ∈ T, (Prod.mk S ⁻¹' V).indicator (fun _ => (1 : ℝ)) ω ∂ν ≤ e₀ * T.card := by
      calc _ ≤ ∫ _ω, e₀ * (T.card : ℝ) ∂ν := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_) (integrable_const _)
              (Filter.Eventually.of_forall hpt)
            exact Finset.sum_nonneg fun S _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
        _ = e₀ * T.card := by simp
    calc (T.card : ℝ)⁻¹ * _ ≤ (T.card : ℝ)⁻¹ * (e₀ * T.card) := by gcongr
      _ = e₀ := by field_simp
  have hWbound : ((L.instanceLaw n).prod ν).real W ≤ β + e₀ := by
    haveI : IsProbabilityMeasure (L.instanceLaw n) := by
      rw [hInst]; exact F15_uf_isProb T (Fintype.piFinset_nonempty.2 htne)
    calc _ ≤ ((L.instanceLaw n).prod ν).real (Neq ∪ V) := measureReal_mono hWsub
      _ ≤ ((L.instanceLaw n).prod ν).real Neq + ((L.instanceLaw n).prod ν).real V :=
          measureReal_union_le _ _
      _ ≤ β + e₀ := add_le_add hneq hVbound
  rw [hWsum] at hsum1
  calc _ ≤ T.card * ζ + T.card * ((L.instanceLaw n).prod ν).real W := hsum1
    _ ≤ T.card * ζ + T.card * (β + e₀) := by gcongr
    _ = _ := by ring

lemma F15_core.{u} (L : Layout) (n : Fin L.B → ℕ) (P : ℕ) (γ ε ε₀ ρ ζ e₀ β : ℝ)
    (hε : 0 ≤ ε) (hεε : ε ≤ ε₀)
    (hn : L.sizesValid n)
    (hlegal : ∀ S : L.Books, L.booksValid S → LegalOracle (L.targetLaw S γ) ε (L.oracle γ ε ρ S))
    (hmeas : ∀ S : L.Books, L.booksValid S → Measurable (L.oracle γ ε ρ S) ∧
      (∀ r, Measurable (L.truncated γ ε ρ S r)) ∧
      ∀ T : Finset (Cube L.m), T.Nonempty → MeasurableSet (recognizingEvent L.B ε ρ γ T))
    (haccept : ∀ j (T : Finset (Cube L.m)), T.card = n j →
      1 - ζ ≤ (blockLaw T γ).real (recognizingEvent L.B ε ρ γ T))
    (hblind : ∀ j x, (codebookLaw L.m (n j)).real {T | x ∈ recognizingEvent L.B ε ρ γ T} ≤ e₀)
    (hcoup : ∀ (R : ℕ) (hR : R < L.B) (Ω : Type u) [MeasurableSpace Ω] (ν : Measure Ω)
      [IsProbabilityMeasure ν] (A : ParallelAlgorithm (Query L.d) (E L.d) (E L.d) Ω P R),
      ((L.instanceLaw n).prod ν).real {Sω | A.result (fun _ => L.oracle γ ε ρ Sω.1) Sω.2 ≠
        progressiveResult A (Nat.le_of_lt hR) (fun r S => L.truncated γ ε ρ S (r.val+1)) Sω} ≤ β ∧
      DependsOnPrefix R (progressiveResult A (Nat.le_of_lt hR)
        (fun (r : Fin L.B) (S : L.Books) => L.truncated γ ε ρ S (r.val+1))))
    (hiso : (L.instanceLaw n).real
      {S | ¬ IsNearIsotropic (L.targetLaw S γ) γ ((L.d : ℝ) ^ (-10 : ℤ))} ≤ 1 / 2)
    (hsmall : ζ + β + e₀ ≤ 3 / 10000) :
    ∃ K : ℕ, 0 < K ∧ ∃ μ : Measure (Fin K), IsProbabilityMeasure μ ∧
    ∃ C : Fin K → Finset (E L.d), ∃ o : Fin K → Query L.d → E L.d,
      (∀ i, (C i).Nonempty ∧
        IsNearIsotropic (mixture (C i) γ) γ ((L.d : ℝ) ^ (-10 : ℤ)) ∧
        LegalOracle (mixture (C i) γ) ε₀ (o i)) ∧
      ∀ R : ℕ, R < L.B →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
        (A : ParallelAlgorithm (Query L.d) (E L.d) (E L.d) Ω P R),
        (9 / 10 : ℝ) ≤ μ.real {i | (9 / 10 : ℝ) ≤
          PolySampIso.tvDist (A.outputLaw ν (o i)) (mixture (C i) γ)} := by
  classical
  set t : Fin L.B → Finset (Finset (Cube L.m)) := fun j => (Finset.univ : Finset (Cube L.m)).powersetCard (n j)
    with ht
  set T := Fintype.piFinset t with hT
  have hInst : L.instanceLaw n = uniformFinset T := (infra_uniform_laws L (fun _ => ∅) n 0 ∅).2.2.2
  have hTmem : ∀ S ∈ T, ∀ j, (S j).card = n j := by
    intro S hS j
    have := (Fintype.mem_piFinset.1 hS) j
    exact (Finset.mem_powersetCard.1 this).2
  have hTvalid : ∀ S ∈ T, L.booksValid S := by
    intro S hS j
    rw [← Finset.card_pos, hTmem S hS j]; exact (hn j).1
  have htne : ∀ j, (t j).Nonempty := by
    intro j; rw [ht, Finset.powersetCard_nonempty]; simpa [Cube] using (hn j).2
  have hTne : T.Nonempty := Fintype.piFinset_nonempty.2 htne
  have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hTne.card_pos
  set iso : L.Books → Prop := fun S => IsNearIsotropic (L.targetLaw S γ) γ ((L.d : ℝ) ^ (-10 : ℤ))
    with hiso_def
  set G := T.filter iso with hG
  have hGcard : (T.card : ℝ) / 2 ≤ G.card := by
    have h := hiso
    rw [hInst, F15_uf_apply, div_le_iff₀ hTpos] at h
    have hc := Finset.card_filter_add_card_filter_not (s := T) (p := iso)
    have hc' : ((G.card : ℕ) : ℝ) + ((T.filter (fun S => ¬ iso S)).card : ℝ) = T.card := by
      exact_mod_cast hc
    have : ((T.filter (fun S => S ∈ {S | ¬ iso S})).card : ℝ) =
        ((T.filter (fun S => ¬ iso S)).card : ℝ) := rfl
    linarith
  have hGpos : 0 < G.card := by
    have : (0 : ℝ) < G.card := by linarith
    exact_mod_cast this
  set K := G.card with hK
  let book : Fin K → L.Books := fun i => (G.equivFin.symm i).1
  have hbookG : ∀ i, book i ∈ G := fun i => (G.equivFin.symm i).2
  have hbookT : ∀ i, book i ∈ T := fun i => (Finset.mem_filter.1 (hbookG i)).1
  have hbookIso : ∀ i, iso (book i) := fun i => (Finset.mem_filter.1 (hbookG i)).2
  set cen : L.Books → Finset (E L.d) := fun S =>
    (Fintype.piFinset S ×ˢ (Finset.univ : Finset (Cube L.pad))).image
      (fun yz => L.join (fun j => vertex (yz.1 j)) (vertex yz.2)) with hcen
  have hmix : ∀ S : L.Books, mixture (cen S) γ = L.targetLaw S γ := by
    intro S
    unfold mixture Layout.targetLaw
    rw [(infra_uniform_laws L S n 0 ∅).2.2.1]
  refine ⟨K, hGpos, uniformFinset Finset.univ, F15_uf_isProb _ ⟨⟨0, hGpos⟩, Finset.mem_univ _⟩,
    fun i => cen (book i), fun i => L.oracle γ ε ρ (book i), ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · refine Finset.Nonempty.image ?_ _
      exact Finset.Nonempty.product (Fintype.piFinset_nonempty.2 (hTvalid _ (hbookT i)))
        Finset.univ_nonempty
    · rw [hmix]; exact hbookIso i
    · rw [hmix]
      have h := hlegal _ (hTvalid _ (hbookT i))
      refine ⟨h.1, fun σ => (h.2 σ).trans (ENNReal.ofReal_le_ofReal ?_)⟩
      gcongr
  · intro R hR Ω _ ν _ A
    obtain ⟨hneq, hdep⟩ := hcoup R hR Ω ν A
    have havg := F15_avg L n P γ ε ρ ζ e₀ β hn hmeas haccept hblind R hR Ω ν A hneq hdep
    set tv : L.Books → ℝ := fun S =>
      PolySampIso.tvDist (A.outputLaw ν (L.oracle γ ε ρ S)) (L.targetLaw S γ) with htv
    have htv1 : ∀ S ∈ T, tv S ≤ 1 := by
      intro S hS
      have hv := hTvalid S hS
      obtain ⟨hmo, -, -⟩ := hmeas S hv
      have hres : Measurable (A.result (fun _ => L.oracle γ ε ρ S)) :=
        A.result_measurable _ (fun _ => hmo)
      haveI : IsProbabilityMeasure (A.outputLaw ν (L.oracle γ ε ρ S)) :=
        Measure.isProbabilityMeasure_map hres.aemeasurable
      haveI : IsProbabilityMeasure (L.targetLaw S γ) := by
        haveI := fun j => F15_blockLaw_prob (S j) (hv j) γ
        haveI := F15_nullLaw_prob L.pad γ
        rw [infra_targetLaw_product]
        exact Measure.isProbabilityMeasure_map (infra_layout_join L).2.2.2.2.2.2.1.measurable.aemeasurable
      exact F15_tv_le_one _ _
    -- bad set
    set Bad := T.filter (fun S => tv S < 9 / 10) with hBad
    have hBadcard : (Bad.card : ℝ) ≤ 3 / 1000 * T.card := by
      have h1 : ∑ S ∈ Bad, (1 - tv S) ≤ ∑ S ∈ T, (1 - tv S) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun S hS _ => by linarith [htv1 S hS])
      have h2 : ∑ S ∈ Bad, (1 / 10 : ℝ) ≤ ∑ S ∈ Bad, (1 - tv S) :=
        Finset.sum_le_sum fun S hS => by
          have := (Finset.mem_filter.1 hS).2; linarith
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      have h3 : ∑ S ∈ T, (1 - tv S) ≤ T.card * (3 / 10000) :=
        havg.trans (by gcongr)
      nlinarith
    -- count in G
    have hGbad : ((G.filter (fun S => ¬ (9 / 10 : ℝ) ≤ tv S)).card : ℝ) ≤ Bad.card := by
      exact_mod_cast Finset.card_le_card (by
        intro S hS
        simp only [hG, Finset.mem_filter] at hS
        simp only [hBad, Finset.mem_filter]
        exact ⟨hS.1.1, lt_of_not_ge hS.2⟩)
    have hgood : (9 / 10 : ℝ) * G.card ≤ (G.filter (fun S => (9 / 10 : ℝ) ≤ tv S)).card := by
      have hc := Finset.card_filter_add_card_filter_not (s := G) (p := (fun S => (9 / 10 : ℝ) ≤ tv S))
      have hc' : ((G.filter (fun S => (9 / 10 : ℝ) ≤ tv S)).card : ℝ) +
          ((G.filter (fun S => ¬ (9 / 10 : ℝ) ≤ tv S)).card : ℝ) = G.card := by exact_mod_cast hc
      nlinarith
    -- transfer to Fin K
    have hcardeq : ((Finset.univ : Finset (Fin K)).filter
        (fun i => (9 / 10 : ℝ) ≤ PolySampIso.tvDist (A.outputLaw ν (L.oracle γ ε ρ (book i)))
          (mixture (cen (book i)) γ))).card = (G.filter (fun S => (9 / 10 : ℝ) ≤ tv S)).card := by
      refine Finset.card_nbij' book (fun S => if h : S ∈ G then G.equivFin ⟨S, h⟩ else ⟨0, hGpos⟩)
        ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
        rw [hmix] at hi
        exact ⟨hbookG i, hi⟩
      · intro S hS
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hS
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        rw [dif_pos hS.1, hmix]
        have : book (G.equivFin ⟨S, hS.1⟩) = S := by simp [book]
        rw [this]; exact hS.2
      · intro i _
        simp only [dif_pos (hbookG i), book]
        simp
      · intro S hS
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hS
        simp only [dif_pos hS.1, book]
        simp
    rw [F15_uf_apply]
    simp only [Set.mem_ofPred_eq]
    rw [hcardeq, Finset.card_univ, Fintype.card_fin, le_div_iff₀ (by exact_mod_cast hGpos)]
    exact hgood


lemma F15_largeH (d m B P : ℕ) (γ ε : ℝ) (hγ : 0 < γ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hP : 1 ≤ P)
    (hm : 2 ≤ m) (hmd : m ≤ d) (hBd : B ≤ d) (hB : 1 ≤ B) (hd : 10 ≤ d) (hdγ : 1 ≤ γ ^ 2 * d) :
    LargeH d m B P γ ε (1/10) (12 * Real.log (d * P / (ε * (1/10)))) := by
  have hdR : (10 : ℝ) ≤ d := by exact_mod_cast hd
  have hPR : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmdR : (m : ℝ) ≤ d := by exact_mod_cast hmd
  have hBdR : (B : ℝ) ≤ d := by exact_mod_cast hBd
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB
  set y : ℝ := d * P / (ε * (1/10)) with hy
  have hy1 : 10 * d * P ≤ y := by
    rw [hy, le_div_iff₀ (by positivity)]; nlinarith [mul_pos (by positivity : (0:ℝ) < d) (by positivity : (0:ℝ) < P)]
  have hy2 : 10 * d / ε ≤ y := by
    rw [hy, div_le_div_iff₀ hε0 (by positivity)]; nlinarith [mul_pos (by positivity : (0:ℝ) < d) hε0]
  have hypos : 0 < y := by positivity
  have hy100 : 100 ≤ y := by nlinarith
  have hy4 : y ^ 4 ≤ y ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hH : 12 * Real.log y = Real.log (y ^ 12) := by rw [Real.log_pow]; push_cast; ring
  unfold LargeH
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : 1 < Real.log y := by
      rw [Real.lt_log_iff_exp_lt hypos]; linarith [Real.exp_one_lt_d9]
    linarith
  · rw [hH]
    unfold hidingBudget
    apply Real.log_le_log (by positivity)
    have e1 : 1 / ((1/10 : ℝ) ^ 2 / (100 * P * d ^ 3)) = 10000 * P * d ^ 3 := by field_simp; norm_num
    rw [e1]
    have : (10 * d * P) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by positivity) hy1 4
    have h2 : (10000:ℝ) * P * d ^ 3 ≤ (10 * d * P) ^ 4 := by
      have : (P : ℝ) ≤ P ^ 4 := le_self_pow₀ hPR (by norm_num)
      have : (d : ℝ) ^ 3 ≤ d ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      calc (10000 : ℝ) * P * d ^ 3 ≤ 10000 * (P:ℝ) ^ 4 * (d:ℝ) ^ 4 := by gcongr
        _ = (10 * (d:ℝ) * P) ^ 4 := by ring
    linarith
  · rw [hH]
    unfold gateBudget localBudget
    have hb : 0 < (ε / (8 * B)) ^ 2 * γ ^ 2 / (16 * m) := by positivity
    apply Real.log_le_log (by positivity)
    rw [one_div_le (lt_min (by norm_num) hb) (by positivity)]
    apply le_min
    · rw [div_le_iff₀ (by positivity)]
      have : (100:ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy100 4
      nlinarith
    · rw [div_le_iff₀ (by positivity)]
      have h1 : (10 * d / ε) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by positivity) hy2 4
      have h3 : (10 * d / ε) ^ 4 = 10000 * d ^ 4 / ε ^ 4 := by ring
      -- 1/y^12 * stuff: show 1 / y^12 ≤ ... i.e. y^12 * b ≥ 1
      have key : 1 ≤ y ^ 12 * ((ε / (8 * B)) ^ 2 * γ ^ 2 / (16 * m)) := by
        have hb' : (ε / (8 * B)) ^ 2 * γ ^ 2 / (16 * m) = ε ^ 2 * γ ^ 2 / (1024 * B ^ 2 * m) := by
          field_simp; ring
        rw [hb']
        have hden : 0 < 1024 * (B:ℝ) ^ 2 * m := by positivity
        rw [mul_div_assoc', le_div_iff₀ hden, one_mul]
        have hε4 : ε ^ 4 ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num)
        have hyε : 10000 * d ^ 4 ≤ y ^ 4 * ε ^ 4 := by
          rw [h3, div_le_iff₀ (by positivity)] at h1; linarith
        have hB2 : (B:ℝ) ^ 2 * m ≤ (d:ℝ) ^ 3 := by
          calc (B:ℝ) ^ 2 * m ≤ (d:ℝ) ^ 2 * (d:ℝ) := by gcongr
            _ = (d:ℝ) ^ 3 := by ring
        have hy12 : y ^ 4 * ε ^ 4 ≤ y ^ 12 * ε ^ 2 :=
          mul_le_mul hy4 hε4 (by positivity) (by positivity)
        have hA : 10000 * (d:ℝ) ^ 4 * γ ^ 2 ≤ y ^ 12 * ε ^ 2 * γ ^ 2 :=
          mul_le_mul_of_nonneg_right (hyε.trans hy12) (sq_nonneg γ)
        have hC : 10000 * (d:ℝ) ^ 3 ≤ 10000 * (d:ℝ) ^ 4 * γ ^ 2 := by
          have : (d:ℝ) ^ 4 * γ ^ 2 = (d:ℝ) ^ 3 * (γ ^ 2 * d) := by ring
          rw [mul_assoc, this]
          have : (0:ℝ) ≤ (d:ℝ) ^ 3 := by positivity
          nlinarith
        nlinarith
      linarith
  · have hexpH : Real.exp (-(12 * Real.log y)) = 1 / y ^ 12 := by
      rw [Real.exp_neg, hH, Real.exp_log (by positivity), one_div]
    rw [hexpH]
    have hlog : Real.log (1 + (2:ℝ) ^ m) ≤ m + 1 := by
      rw [Real.log_le_iff_le_exp (by positivity)]
      have he2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2m : (2:ℝ) ^ m ≤ Real.exp m := by
        rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ (by norm_num) he2 m
      have h1m : (1:ℝ) ≤ Real.exp m := Real.one_le_exp (by positivity)
      rw [Real.exp_add, mul_comm]
      nlinarith [Real.exp_pos (m:ℝ)]
    unfold hidingBudget localBudget
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hyε : 10 * (d:ℝ) ≤ y * ε := by rw [div_le_iff₀ hε0] at hy2; linarith
    have hy10 : (10 * (d:ℝ) * P) ^ 10 ≤ y ^ 10 := pow_le_pow_left₀ (by positivity) hy1 10
    have hP10 : (P:ℝ) ≤ P ^ 10 := le_self_pow₀ hPR (by norm_num)
    have hbig : (10:ℝ) ^ 12 * d ^ 12 * P ≤ y ^ 12 * ε ^ 2 := by
      have e1 : y ^ 12 * ε ^ 2 = (y * ε) ^ 2 * y ^ 10 := by ring
      rw [e1]
      have : (10 * (d:ℝ)) ^ 2 ≤ (y * ε) ^ 2 := pow_le_pow_left₀ (by positivity) hyε 2
      calc (10:ℝ) ^ 12 * d ^ 12 * P ≤ (10 * (d:ℝ)) ^ 2 * (10 * (d:ℝ) * P) ^ 10 := by
            have : (10 * (d:ℝ)) ^ 2 * (10 * (d:ℝ) * P) ^ 10 = 10 ^ 12 * d ^ 12 * P ^ 10 := by ring
            rw [this]; gcongr
        _ ≤ (y * ε) ^ 2 * y ^ 10 := by gcongr
    -- target inequality
    have hden : 0 < 8 * Real.exp 1 * (m:ℝ) ^ 2 := by positivity
    rw [le_div_iff₀ hden]
    have hd8 : (0:ℝ) < y ^ 12 := by positivity
    have lhs : 2 * Real.log (1 + 2 ^ m) * (1 / y ^ 12) * (8 * Real.exp 1 * (m:ℝ) ^ 2) ≤
        2 * (2 * d) * (1 / y ^ 12) * (8 * 3 * (d:ℝ) ^ 2) := by
      have hm1 : (m:ℝ) + 1 ≤ 2 * d := by linarith
      have hlog0 : 0 ≤ Real.log (1 + (2:ℝ) ^ m) := Real.log_nonneg (by linarith [pow_pos (by norm_num : (0:ℝ) < 2) m])
      gcongr
      · linarith
    refine lhs.trans ?_
    have rhs : (1/10:ℝ) ^ 2 / (100 * P * d ^ 3) * γ ^ 2 * (ε / (8 * B)) ^ 2 =
        γ ^ 2 * ε ^ 2 / (640000 * P * d ^ 3 * B ^ 2) := by field_simp; ring
    rw [rhs, show 2 * (2 * (d:ℝ)) * (1 / y ^ 12) * (8 * 3 * (d:ℝ) ^ 2) = 96 * (d:ℝ) ^ 3 / y ^ 12 by
      field_simp; ring, div_le_div_iff₀ hd8 (by positivity)]
    have hB2 : (B:ℝ) ^ 2 ≤ (d:ℝ) ^ 2 := by gcongr
    have h1 : 96 * (d:ℝ) ^ 3 * (640000 * P * d ^ 3 * B ^ 2) ≤ 96 * 640000 * P * (d:ℝ) ^ 8 := by
      have : 96 * (d:ℝ) ^ 3 * (640000 * P * d ^ 3 * B ^ 2) = 96 * 640000 * P * d ^ 6 * B ^ 2 := by ring
      rw [this, show 96 * 640000 * (P:ℝ) * (d:ℝ) ^ 8 = 96 * 640000 * P * d ^ 6 * d ^ 2 by ring]
      gcongr
    have h2 : γ ^ 2 * (10 ^ 12 * (d:ℝ) ^ 12 * P) ≤ γ ^ 2 * ε ^ 2 * y ^ 12 := by
      have := mul_le_mul_of_nonneg_left hbig (sq_nonneg γ)
      calc γ ^ 2 * (10 ^ 12 * (d:ℝ) ^ 12 * P) ≤ γ ^ 2 * (y ^ 12 * ε ^ 2) := this
        _ = γ ^ 2 * ε ^ 2 * y ^ 12 := by ring
    have h3 : 10 ^ 12 * (d:ℝ) ^ 11 * P ≤ γ ^ 2 * (10 ^ 12 * (d:ℝ) ^ 12 * P) := by
      have : γ ^ 2 * (10 ^ 12 * (d:ℝ) ^ 12 * P) = (γ ^ 2 * d) * (10 ^ 12 * (d:ℝ) ^ 11 * P) := by ring
      rw [this]
      have : (0:ℝ) ≤ 10 ^ 12 * (d:ℝ) ^ 11 * P := by positivity
      exact le_mul_of_one_le_left this hdγ
    have h4 : 96 * 640000 * (P:ℝ) * (d:ℝ) ^ 8 ≤ 10 ^ 12 * (d:ℝ) ^ 11 * P := by
      have h8 : (d:ℝ) ^ 8 ≤ (d:ℝ) ^ 11 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have hP0 : (0:ℝ) ≤ P := by positivity
      calc 96 * 640000 * (P:ℝ) * (d:ℝ) ^ 8 ≤ 10 ^ 12 * (P:ℝ) * (d:ℝ) ^ 11 := by gcongr; norm_num
        _ = _ := by ring
    linarith

theorem solution (γ : ℝ) (hγ : 0 < γ) (a b : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, 2 ≤ d₀ ∧
    ∀ d : ℕ, d₀ ≤ d → ∀ P : ℕ, 1 ≤ P → P ≤ d ^ a →
    ∀ ε : ℝ, 0 < ε → (d : ℝ) ^ (-(b : ℤ)) ≤ ε →
    ∃ K : ℕ, 0 < K ∧ ∃ μ : Measure (Fin K), IsProbabilityMeasure μ ∧
    ∃ C : Fin K → Finset (E d), ∃ o : Fin K → Query d → E d,
      (∀ i, (C i).Nonempty ∧
        IsNearIsotropic (mixture (C i) γ) γ ((d : ℝ) ^ (-10 : ℤ)) ∧
        LegalOracle (mixture (C i) γ) ε (o i)) ∧
      ∀ R : ℕ, (R : ℝ) ≤ c * (d / Real.log d : ℝ) ^ (1 / 3 : ℝ) →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
        (A : ParallelAlgorithm (Query d) (E d) (E d) Ω P R),
        (9 / 10 : ℝ) ≤ μ.real {i | (9 / 10 : ℝ) ≤
          PolySampIso.tvDist (A.outputLaw ν (o i)) (mixture (C i) γ)} := by
  set α := informationLevel 1 γ with hαdef
  have hα : 0 < α := (infra_informationLevel_pos_lip 1 le_rfl).1 γ hγ
  have hαm : ∀ m, 1 ≤ m → informationLevel m γ = α := by
    intro m hm
    rw [(infra_logLikelihood_coord m γ hγ).2.2 hm, hαdef, (infra_logLikelihood_coord 1 γ hγ).2.2 le_rfl]
  obtain ⟨C9, hC9, hA9⟩ := lemma_A_9.{u_1} γ hγ
  obtain ⟨C1, hC1, d1, hd1, hA1⟩ := lemma_A_1 γ (α / 4) (α / 2) 12 C9 hγ (by positivity)
    (by linarith) (by linarith) (by norm_num) hC9 a b 1
  obtain ⟨⟨c2, hc2, d2, hd2, hA2⟩, -⟩ := lemma_A_2 (α / 4) C1 (by positivity) (by linarith)
  have hC1pos : 0 < C1 := by linarith
  refine ⟨1 / (2 * C1), by positivity,
    max d1 (max d2 (max 10 (⌈(C1 / c2) ^ 2⌉₊ + ⌈1 / γ ^ 2⌉₊ + 3))), ?_, ?_⟩
  · exact le_trans hd1 (le_max_left _ _)
  intro d hd P hP1 hPa ε hε hεb
  have hdd1 : d1 ≤ d := le_trans (le_max_left _ _) hd
  have hdd2 : d2 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hd10 : 10 ≤ d := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hd
  have hdbig : ⌈(C1 / c2) ^ 2⌉₊ + ⌈1 / γ ^ 2⌉₊ + 3 ≤ d := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hd
  have hdR : (10 : ℝ) ≤ d := by exact_mod_cast hd10
  have hdpos : (0 : ℝ) < d := by linarith
  have hdC : (C1 / c2) ^ 2 ≤ (d : ℝ) := by
    have h1 := Nat.le_ceil ((C1 / c2) ^ 2)
    have h2 : ((⌈(C1 / c2) ^ 2⌉₊ : ℕ) : ℝ) ≤ d := by exact_mod_cast le_trans (by omega) hdbig
    linarith
  have hdγ : 1 ≤ γ ^ 2 * d := by
    have h1 := Nat.le_ceil (1 / γ ^ 2)
    have h2 : ((⌈1 / γ ^ 2⌉₊ : ℕ) : ℝ) ≤ d := by exact_mod_cast le_trans (by omega) hdbig
    have : 1 / γ ^ 2 ≤ d := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith
  set ε' := min ε 1 with hε'
  have hε'0 : 0 < ε' := lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  have hdb1 : (d : ℝ) ^ (-(b : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hρd : (d : ℝ) ^ (-((1 : ℕ) : ℤ)) ≤ 1 / 10 := by
    rw [Nat.cast_one, zpow_neg_one, one_div]
    exact inv_anti₀ (by norm_num) hdR
  obtain ⟨L, n, hLd, hLm, -, hm2, hmg, hn, -, hrates, -, hsep, hB1, -, hm1, -, -, -, -, -, hmargin,
    hζ, hexp, hRPB⟩ := hA1 d hdd1 P hP1 hPa ε' (1 / 10) hε'0 (le_min hεb hdb1) hε'1 (by norm_num)
      hρd le_rfl
  have hLm1 : 1 ≤ L.m := by omega
  have hBd : L.B ≤ d := by
    rw [← hLd]; unfold Layout.d; nlinarith [L.m_pos]
  have hmd : L.m ≤ d := by
    rw [← hLd]; unfold Layout.d; nlinarith [L.B_pos]
  have hLH : LargeH L.d L.m L.B P γ ε' (1 / 10) (L.publicH P ε' (1 / 10) 12) := by
    rw [hLd]
    unfold Layout.publicH
    rw [hLd]
    exact F15_largeH d L.m L.B P γ ε' hγ hε'0 hε'1 hP1 hm2 hmd hBd L.B_pos hd10 hdγ
  -- near isotropy
  have hiso : (L.instanceLaw n).real
      {S | ¬ IsNearIsotropic (L.targetLaw S γ) γ ((L.d : ℝ) ^ (-10 : ℤ))} ≤ 1 / 2 := by
    have h := hA2 L n γ (by rw [hLd]; exact hdd2) hγ hn (by rw [hLd]; exact hm1)
      (fun j => (hrates j).1)
    refine h.trans ?_
    -- m ≥ 1/c2
    have hX : C1 / c2 ≤ (d : ℝ) ^ (2 / 3 : ℝ) * Real.log d ^ (1 / 3 : ℝ) := by
      have hsq : C1 / c2 ≤ Real.sqrt d := Real.le_sqrt_of_sq_le hdC
      have h23 : Real.sqrt d ≤ (d : ℝ) ^ (2 / 3 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hlog : 1 ≤ Real.log d := by
        rw [Real.le_log_iff_exp_le hdpos]; linarith [Real.exp_one_lt_d9]
      have hl3 : 1 ≤ Real.log d ^ (1 / 3 : ℝ) := Real.one_le_rpow hlog (by norm_num)
      have : 0 ≤ (d : ℝ) ^ (2 / 3 : ℝ) := by positivity
      nlinarith
    have hmc : 1 / c2 ≤ (L.m : ℝ) := by
      have : (C1 / c2) / C1 ≤ ((d : ℝ) ^ (2 / 3 : ℝ) * Real.log d ^ (1 / 3 : ℝ)) / C1 :=
        div_le_div_of_nonneg_right hX hC1pos.le
      rw [div_div_cancel_left' hC1pos.ne'] at this
      rw [one_div]; linarith
    have : 1 ≤ c2 * L.m := by
      rw [div_le_iff₀ hc2] at hmc; linarith
    calc Real.exp (-c2 * L.m) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      _ ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.exp_one_gt_d9]
  -- A_14 facts
  have hA14 := fun j : Fin L.B => lemma_A_14 L.m L.B (n j) hm2 L.B_pos γ ε' (1 / 10) (α / 4) (α / 2)
    hγ hmg hε'0 hε'1 (by norm_num) (by norm_num) (by positivity) (by linarith)
    (by rw [hαm L.m hLm1]; linarith) (by rw [hαm L.m hLm1]; exact hmargin) (hn j).1 (hn j).2
    (hrates j).2
  have hhm : ∀ x : ℝ, Real.exp (-((informationLevel L.m γ - α / 2) / 2) * L.m) ≤ (1 / 10) ^ 2 / 100 := by
    intro _; rw [hαm L.m hLm1]; exact hexp
  have key := F15_core.{u_1} L n P γ ε' ε (1 / 10) (gateBudget L.m L.B ε' (1 / 10) γ)
    ((1 / 10) ^ 2 / 100) ((1 / 10) ^ 2 / 100) hε'0.le hε'ε hn
    (fun S hS => (lemma_A_7 L (by rw [hLd]; exact hLm) γ ε' (1 / 10) hγ hm2 hmg hε'0 hε'1
      (by norm_num) (by norm_num) S hS).2)
    (fun S hS => infra_oracle_measurable L γ ε' (1 / 10) hγ S hS)
    (fun j T hT => ((hA14 j).1 T hT).2)
    (fun j x => (((hA14 j).2.1 x).trans (hA14 j).2.2.1).trans (hhm 0))
    (by
      intro R hR Ω _ ν _ A
      have h := hA9 L n P ε' (1 / 10) (L.publicH P ε' (1 / 10) 12) (by rw [hLd]; exact hLm) hm2 hmg
        hn hP1 hε'0 hε'1 (by norm_num) (by norm_num) hLH hsep R hR Ω ν A
      refine ⟨h.2.1.trans ?_, h.2.2.2⟩
      have := hRPB R hR
      rw [← hLd] at this
      refine this.trans ?_
      rw [hLd]
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      nlinarith)
    hiso (by norm_num at hζ ⊢; linarith)
  have hZ : 0 < ((d : ℝ) / Real.log d) ^ (1 / 3 : ℝ) := by
    have hlog : 0 < Real.log d := Real.log_pos (by linarith)
    positivity
  rw [← hLd]
  obtain ⟨K, hK, μ, hμ, C, o, hCo, hR⟩ := key
  refine ⟨K, hK, μ, hμ, C, o, hCo, fun R hRc Ω _ ν _ A => hR R ?_ Ω ν A⟩
  rw [hLd] at hRc
  have h1 : (R : ℝ) < L.B := by
    calc (R : ℝ) ≤ 1 / (2 * C1) * ((d : ℝ) / Real.log d) ^ (1 / 3 : ℝ) := hRc
      _ < ((d : ℝ) / Real.log d) ^ (1 / 3 : ℝ) / C1 := by
          rw [div_eq_mul_inv, mul_comm]
          apply mul_lt_mul_of_pos_left _ hZ
          rw [one_mul]
          exact inv_strictAnti₀ hC1pos (by linarith)
      _ ≤ L.B := hB1
  exact_mod_cast h1
