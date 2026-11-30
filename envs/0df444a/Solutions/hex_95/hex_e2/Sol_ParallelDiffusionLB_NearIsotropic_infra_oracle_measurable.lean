-- Prove2me | solution 1 for ParallelDiffusionLB.NearIsotropic.infra_oracle_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:53:53.903825+00:00
-- url     : https://prove2.me/submissions/9329c766-b14d-4dcc-af26-0d083af9d2aa

import Definitions.hex_35.hex_fe.Def_ParallelDiffusionLB_NearIsotropic_Product

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section
open ParallelDiffusionLB.NearIsotropic

namespace F7meas

abbrev PosR := {τ : ℝ // 0 < τ}

lemma single_cont (m : ℕ) (c : Fin m) : Continuous (fun t : ℝ => EuclideanSpace.single c t) := by
  have : (fun t : ℝ => EuclideanSpace.single c t) =
      fun t : ℝ => (WithLp.toLp 2 (Pi.single c t : Fin m → ℝ) : E m) := by
    funext t; rfl
  rw [this]
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  by_cases h : i = c
  · subst h; simp only [Pi.single_eq_same]; exact continuous_id
  · simp only [Pi.single_eq_of_ne h]; exact continuous_const

lemma gd_cont_x (m : ℕ) (τ : ℝ) : Continuous (fun x : E m => gaussianDensity m τ x) := by
  unfold gaussianDensity; fun_prop

lemma gd_pos (m : ℕ) (τ : ℝ) (hτ : 0 < τ) (x : E m) : 0 < gaussianDensity m τ x := by
  unfold gaussianDensity
  have : 0 < Real.sqrt (2 * Real.pi) * τ := mul_pos (Real.sqrt_pos.2 (by positivity)) hτ
  exact mul_pos (zpow_pos this _) (Real.exp_pos _)

lemma gd_cont (m : ℕ) (c : E m) :
    Continuous (fun p : PosR × E m => gaussianDensity m p.1.1 (p.2 - c)) := by
  unfold gaussianDensity
  apply Continuous.mul
  · apply Continuous.zpow₀ (by fun_prop)
    intro a; left
    exact (mul_pos (Real.sqrt_pos.2 (by positivity)) a.1.2).ne'
  · apply Continuous.rexp
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro a; have := a.1.2; positivity

lemma smoothDensity_codePrior {m : ℕ} (T : Finset (Cube m)) (τ : ℝ) (x : E m) :
    smoothDensity (codePrior T) τ x =
      (T.card : ℝ)⁻¹ * ∑ y ∈ T, gaussianDensity m τ (x - vertex y) := by
  unfold smoothDensity codePrior uniformFinset
  have hc : Continuous (fun y : E m => gaussianDensity m τ (x - y)) :=
    (gd_cont_x m τ).comp (continuous_const.sub continuous_id)
  rw [integral_map (Measurable.of_discrete).aemeasurable hc.aestronglyMeasurable]
  rw [integral_smul_measure, integral_finsetSum_measure]
  · simp [integral_dirac, smul_eq_mul, ENNReal.toReal_inv]
  · intro y _
    exact integrable_dirac enorm_lt_top

lemma sd_pos {m : ℕ} (T : Finset (Cube m)) (hT : T.Nonempty) (τ : ℝ) (hτ : 0 < τ) (x : E m) :
    0 < smoothDensity (codePrior T) τ x := by
  rw [smoothDensity_codePrior]
  apply mul_pos (inv_pos.2 (by exact_mod_cast hT.card_pos))
  exact Finset.sum_pos (fun y _ => gd_pos m τ hτ _) hT

lemma sd_cont {m : ℕ} (T : Finset (Cube m)) :
    Continuous (fun p : PosR × E m => smoothDensity (codePrior T) p.1.1 p.2) := by
  simp_rw [smoothDensity_codePrior]
  apply continuous_const.mul
  apply continuous_finsetSum
  intro y _
  have := gd_cont m (vertex y)
  exact this

lemma logsd_cont {m : ℕ} (T : Finset (Cube m)) (hT : T.Nonempty) :
    Continuous (Function.uncurry
      (fun (τ : PosR) (x : E m) => Real.log (smoothDensity (codePrior T) τ.1 x))) := by
  exact (sd_cont T).log (fun p => (sd_pos T hT p.1.1 p.1.2 p.2).ne')

lemma score_meas {m : ℕ} (T : Finset (Cube m)) (hT : T.Nonempty) :
    Measurable (fun p : PosR × E m => score (codePrior T) p.1.1 p.2) := by
  have h := measurable_fderiv_with_param ℝ (logsd_cont T hT)
  exact (InnerProductSpace.toDual ℝ (E m)).symm.continuous.measurable.comp h

lemma cube_univ_ne (m : ℕ) : (Finset.univ : Finset (Cube m)).Nonempty := Finset.univ_nonempty

lemma null_meas (m : ℕ) : Measurable (fun p : PosR × E m => nullScore m p.1.1 p.2) :=
  score_meas (m := m) Finset.univ (cube_univ_ne m)

lemma ll_cont {m : ℕ} (y : Cube m) :
    Continuous (fun p : PosR × E m => logLikelihood p.1.1 y p.2) := by
  unfold logLikelihood likelihood
  have h1 := gd_cont m (vertex y)
  have h2 := sd_cont (m := m) Finset.univ
  apply Continuous.log (h1.div h2 (fun p => (sd_pos _ (cube_univ_ne m) p.1.1 p.1.2 p.2).ne'))
  intro p
  exact (div_pos (gd_pos m _ p.1.2 _) (sd_pos _ (cube_univ_ne m) p.1.1 p.1.2 p.2)).ne'

lemma info_meas (m : ℕ) : Measurable (fun τ : PosR => informationLevel m τ.1) := by
  unfold informationLevel
  apply Measurable.div_const
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
    (f := fun (τ : PosR) (yz : Cube m × E m) => logLikelihood τ.1 yz.1 (vertex yz.1 + τ.1 • yz.2))
  apply Measurable.stronglyMeasurable
  have hg : Measurable (fun q : Cube m × (PosR × E m) =>
      logLikelihood q.2.1.1 q.1 (vertex q.1 + q.2.1.1 • q.2.2)) := by
    apply measurable_from_prod_countable_right
    intro y
    have hc : Continuous (fun r : PosR × E m => logLikelihood r.1.1 y (vertex y + r.1.1 • r.2)) :=
      (ll_cont y).comp (by fun_prop : Continuous (fun r : PosR × E m => (r.1, vertex y + r.1.1 • r.2)))
    exact hc.measurable
  exact hg.comp (by fun_prop : Measurable (fun p : PosR × (Cube m × E m) => (p.2.1, (p.1, p.2.2))))

lemma fisher_meas {m : ℕ} (T : Finset (Cube m)) (hT : T.Nonempty) :
    Measurable (fun τ : PosR => fisherError T τ.1) := by
  set G : PosR × E m → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (‖score (codePrior T) q.1.1 q.2 - nullScore m q.1.1 q.2‖ ^ 2) with hGdef
  have hG : Measurable G := by
    have := (score_meas T hT).sub (null_meas m)
    exact ENNReal.measurable_ofReal.comp ((this.norm).pow_const 2)
  have hU : IsFiniteMeasure (uniformFinset T) := by
    constructor
    unfold uniformFinset
    simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, nsmul_eq_mul, mul_one,
      smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (by exact_mod_cast hT.card_pos))
      (ENNReal.natCast_lt_top _)
  have : IsFiniteMeasure (codePrior T) := by
    unfold codePrior; infer_instance
  have key : ∀ τ : PosR, fisherError T τ.1 =
      ∫⁻ p, G (τ, p.1 + τ.1 • p.2) ∂((codePrior T).prod (stdGaussian (E m))) := by
    intro τ
    unfold fisherError squaredError blockLaw blockScore smoothLaw
    have hmeas : Measurable (fun x : E m => ENNReal.ofReal
        (‖score (codePrior T) τ.1 x - nullScore m τ.1 x‖ ^ 2)) := by
      have h := hG.comp ((measurable_const (a := τ)).prodMk (measurable_id (α := E m)))
      exact h
    have hmap : Measurable (fun p : E m × E m => p.1 + τ.1 • p.2) := by fun_prop
    rw [lintegral_map hmeas hmap]
  have : (fun τ : PosR => fisherError T τ.1) =
      fun τ : PosR => ∫⁻ p, G (τ, p.1 + τ.1 • p.2) ∂((codePrior T).prod (stdGaussian (E m))) := by
    funext τ; exact key τ
  rw [this]
  exact (hG.comp (by fun_prop : Measurable
    (fun p : PosR × (E m × E m) => (p.1, p.2.1 + p.1.1 • p.2.2)))).lintegral_prod_right'

section general
variable {α : Type*} [MeasurableSpace α]

lemma localAnswer_meas {m : ℕ} (B : ℕ) (ε : ℝ) (T : Finset (Cube m)) (hT : T.Nonempty)
    (tau : α → PosR) (htau : Measurable tau) (xf : α → E m) (hx : Measurable xf) :
    Measurable (fun a => localAnswer B ε T (tau a).1 (xf a)) := by
  unfold localAnswer
  simp only [ite_apply]
  have h1 : Measurable (fun a => nullScore m (tau a).1 (xf a)) := by
    have h := (null_meas m).comp (htau.prodMk hx); exact h
  have h2 : Measurable (fun a => blockScore T (tau a).1 (xf a)) := by
    have h := (score_meas T hT).comp (htau.prodMk hx); exact h
  have ht : Measurable (fun a => (tau a).1) := measurable_subtype_coe.comp htau
  have h3 : Measurable (fun a => ENNReal.ofReal (localBudget B ε ^ 2 / (4 * (tau a).1 ^ 2))) := by
    apply ENNReal.measurable_ofReal.comp
    fun_prop
  have hs : MeasurableSet {a | fisherError T (tau a).1 ≤
      ENNReal.ofReal (localBudget B ε ^ 2 / (4 * (tau a).1 ^ 2))} :=
    measurableSet_le ((fisher_meas T hT).comp htau) h3
  exact Measurable.ite hs h1 h2

lemma gate_meas {m : ℕ} (B : ℕ) (ε ρ : ℝ) (T : Finset (Cube m)) (hT : T.Nonempty)
    (tau : α → PosR) (htau : Measurable tau) (xf : α → E m) (hx : Measurable xf) :
    Measurable (fun a => gate B ε ρ T (tau a).1 (xf a)) := by
  have hev : (fun a => evidence T (tau a).1 (xf a)) =
      T.sup' hT (fun y a => logLikelihood (tau a).1 y (xf a)) := by
    funext a
    rw [Finset.sup'_apply]
    unfold evidence
    exact (Finset.sup'_eq_csSup_image _ _ _).symm
  have hevm : Measurable (fun a => evidence T (tau a).1 (xf a)) := by
    rw [hev]
    apply Finset.measurable_sup' hT
    intro y _
    have h := (ll_cont y).measurable.comp (htau.prodMk hx); exact h
  have hI : Measurable (fun a => informationLevel m (tau a).1) := (info_meas m).comp htau
  have ht : Measurable (fun a => (tau a).1) := measurable_subtype_coe.comp htau
  unfold gate cutoff gateBudget localBudget
  fun_prop

lemma block_meas (L : Layout) (j : Fin L.B) : Measurable (fun x : E L.d => L.block x j) := by
  have : Continuous (fun x : E L.d => L.block x j) := by unfold Layout.block; fun_prop
  exact this.measurable

lemma padding_meas (L : Layout) : Measurable (fun x : E L.d => L.padding x) := by
  have : Continuous (fun x : E L.d => L.padding x) := by unfold Layout.padding; fun_prop
  exact this.measurable

lemma join_meas (L : Layout) (f : α → Fin L.B → E L.m) (g : α → E L.pad)
    (hf : ∀ j, Measurable (fun a => f a j)) (hg : Measurable g) :
    Measurable (fun a => L.join (f a) (g a)) := by
  unfold Layout.join
  apply Measurable.add
  · apply Finset.measurable_sum
    intro j _
    apply Finset.measurable_sum
    intro i _
    exact (single_cont _ _).measurable.comp
      ((by fun_prop : Continuous (fun x : E L.m => x i)).measurable.comp (hf j))
  · apply Finset.measurable_sum
    intro i _
    exact (single_cont _ _).measurable.comp
      ((by fun_prop : Continuous (fun x : E L.pad => x i)).measurable.comp hg)

lemma oracleBlock_meas (L : Layout) (ε ρ : ℝ) (S : L.Books) (hS : L.booksValid S)
    (tau : α → PosR) (htau : Measurable tau) (xf : α → E L.d) (hx : Measurable xf)
    (j : Fin L.B) :
    Measurable (fun a => L.oracleBlock ε ρ (tau a).1 S (xf a) j) := by
  unfold Layout.oracleBlock
  have hb : ∀ i, Measurable (fun a => L.block (xf a) i) := fun i => (block_meas L i).comp hx
  have hn : Measurable (fun a => nullScore L.m (tau a).1 (L.block (xf a) j)) := by
    have h := (null_meas L.m).comp (htau.prodMk (hb j)); exact h
  have hp : Measurable (fun a => ∏ i ∈ Finset.univ.filter (fun i : Fin L.B => i < j),
      gate L.B ε ρ (S i) (tau a).1 (L.block (xf a) i)) := by
    apply Finset.measurable_prod
    intro i _
    exact gate_meas L.B ε ρ (S i) (hS i) tau htau _ (hb i)
  have hl := (localAnswer_meas L.B ε (S j) (hS j) tau htau _ (hb j)).sub hn
  exact hn.add (hp.smul hl)

end general

lemma tau_meas (d : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    Measurable (fun q : Query d =>
      (⟨Real.sqrt (γ ^ 2 + q.2.val ^ 2), Real.sqrt_pos.2 (by positivity)⟩ : PosR)) := by
  apply Measurable.subtype_mk
  have : Measurable (fun q : Query d => q.2.val) := measurable_subtype_coe.comp measurable_snd
  fun_prop

end F7meas

open F7meas in
theorem solution (L : Layout) (γ ε ρ : ℝ) (hγ : 0 < γ) (S : L.Books)
    (hS : L.booksValid S) :
    Measurable (L.oracle γ ε ρ S) ∧ (∀ r, Measurable (L.truncated γ ε ρ S r)) ∧
    (∀ (T : Finset (Cube L.m)), T.Nonempty → MeasurableSet (recognizingEvent L.B ε ρ γ T)) := by
  have htau := tau_meas L.d γ hγ
  have hx : Measurable (fun q : Query L.d => q.1) := measurable_fst
  have hpad : Measurable (fun q : Query L.d =>
      nullScore L.pad (Real.sqrt (γ ^ 2 + q.2.val ^ 2)) (L.padding q.1)) := by
    have h := (null_meas L.pad).comp (htau.prodMk ((padding_meas L).comp hx)); exact h
  refine ⟨?_, ?_, ?_⟩
  · unfold Layout.oracle Layout.totalOracle
    exact join_meas L _ _ (fun j => oracleBlock_meas L ε ρ S hS _ htau _ hx j) hpad
  · intro r
    unfold Layout.truncated Layout.truncatedTotal
    apply join_meas L _ _ _ hpad
    intro j
    by_cases hj : j.val < r
    · simp only [hj, if_true]
      exact oracleBlock_meas L ε ρ S hS _ htau _ hx j
    · simp only [hj, if_false]
      have h := (null_meas L.m).comp (htau.prodMk ((block_meas L j).comp hx)); exact h
  · intro T hT
    unfold recognizingEvent
    exact measurableSet_eq_fun
      (gate_meas (α := E L.m) L.B ε ρ T hT (fun _ => (⟨γ, hγ⟩ : PosR)) measurable_const id
        measurable_id) measurable_const
