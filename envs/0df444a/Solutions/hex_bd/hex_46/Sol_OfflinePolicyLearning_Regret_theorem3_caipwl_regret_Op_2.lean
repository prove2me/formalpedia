-- Prove2me | solution 2 for OfflinePolicyLearning.Regret.theorem3_caipwl_regret_Op
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-11-30T21:47:24.172579+00:00
-- url     : https://prove2.me/submissions/b2e1358e-0618-49b6-92ea-a0cda8d671c5

import Mathlib
import Definitions.hex_86.hex_a1.Def_OfflinePolicyLearning_Regret_Hamming
import Definitions.hex_f6.hex_b9.Def_OfflinePolicyLearning_Regret_Setting


-- ===== from Basic.lean =====
section
/-! A counterexample model: `X ∼ U(0,1)` (lifted to any universe), deterministic outcomes,
uniform actions on `Fin 2`, and a propensity estimate with a non-square-integrable error. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open OfflinePolicyLearning.Regret

namespace OPLCE

universe u

/-- The feature space: `ℝ`, lifted. -/
abbrev XU := ULift.{u} ℝ

noncomputable def PX0 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

instance : IsProbabilityMeasure PX0 := ⟨by simp [PX0]⟩

/-- `U(0,1)` on the lifted reals. -/
noncomputable def eU : ℝ ≃ᵐ XU.{u} := (MeasurableEquiv.ulift : XU.{u} ≃ᵐ ℝ).symm

lemma eU_apply (x : ℝ) : eU.{u} x = ULift.up x := rfl

noncomputable def PXu : Measure XU.{u} := PX0.map eU

instance : IsProbabilityMeasure PXu.{u} :=
  Measure.isProbabilityMeasure_map eU.measurable.aemeasurable

lemma integral_PXu (f : XU.{u} → ℝ) : ∫ x, f x ∂PXu.{u} = ∫ x, f (ULift.up x) ∂PX0 :=
  integral_map_equiv eU f

lemma lintegral_PXu (f : XU.{u} → ENNReal) : ∫⁻ x, f x ∂PXu.{u} = ∫⁻ x, f (ULift.up x) ∂PX0 :=
  lintegral_map_equiv f eU

lemma integrable_PXu_iff (f : XU.{u} → ℝ) :
    Integrable f PXu.{u} ↔ Integrable (fun x => f (ULift.up x)) PX0 := by
  unfold PXu
  exact integrable_map_equiv eU f

lemma PXu_apply (s : Set XU.{u}) : PXu.{u} s = PX0 (ULift.up ⁻¹' s) := by
  unfold PXu
  rw [MeasurableEquiv.map_apply]; rfl

/-- The mean-reward gap: `g x = -x` on `(0,1)`, clipped. -/
noncomputable def g (x : ℝ) : ℝ := -(max 0 (min x 1))

lemma g_cont : Continuous g := by unfold g; fun_prop

lemma g_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : g x = -x := by
  unfold g; rw [min_eq_left hx.2.le, max_eq_right hx.1.le]

lemma abs_g_le (x : ℝ) : |g x| ≤ 1 := by
  unfold g
  rw [abs_neg, abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_right _ _)

/-- The (deterministic) outcome vector at `x`: `Y(0) = 0`, `Y(1) = g x`. -/
noncomputable def yv (x : XU.{u}) (a : Fin 2) : ℝ := if a = 1 then g x.down else 0

lemma measurable_yv_apply (a : Fin 2) : Measurable fun x : XU.{u} => yv x a := by
  unfold yv
  split_ifs
  · exact g_cont.measurable.comp measurable_down
  · exact measurable_const

lemma measurable_yv : Measurable (yv : XU.{u} → Fin 2 → ℝ) :=
  measurable_pi_lambda _ measurable_yv_apply

lemma abs_yv_le (x : XU.{u}) (a : Fin 2) : |yv x a| ≤ 1 := by
  unfold yv; split_ifs
  · exact abs_g_le _
  · simp

noncomputable def unif : Measure (Fin 2) := (PMF.uniformOfFintype (Fin 2)).toMeasure

lemma unif_singleton (a : Fin 2) : unif {a} = 1 / 2 := by
  unfold unif
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
  simp [PMF.uniformOfFintype_apply]

noncomputable def κY : Kernel XU.{u} (Fin 2 → ℝ) := Kernel.deterministic yv measurable_yv

noncomputable def κA : Kernel XU.{u} (Fin 2) := Kernel.const XU.{u} unif

instance : IsProbabilityMeasure unif := by unfold unif; infer_instance
instance : IsMarkovKernel κY.{u} := by unfold κY; infer_instance
instance : IsMarkovKernel κA.{u} := by unfold κA; infer_instance

/-- The counterexample model. -/
noncomputable def Mdl : Model XU.{u} 2 where
  PX := PXu
  κY := κY
  κA := κA

lemma e_eq (x : XU.{u}) (a : Fin 2) : Mdl.e x a = 1 / 2 := by
  simp [Model.e, Mdl, κA, unif_singleton]

lemma μ_eq (x : XU.{u}) (a : Fin 2) : Mdl.μ x a = yv x a := by
  simp only [Model.μ, Mdl, κY, Kernel.deterministic_apply]
  exact integral_dirac' (fun y : Fin 2 → ℝ => y a) (yv x) (measurable_pi_apply a).stronglyMeasurable

lemma hB_Mdl : ∀ x, ∀ᵐ y ∂(Mdl.{u}.κY x), ∀ a, |y a| ≤ (1 : ℝ) := by
  intro x
  simp only [Mdl, κY, Kernel.deterministic_apply]
  rw [ae_dirac_iff]
  · exact fun a => abs_yv_le x a
  · have : {y : Fin 2 → ℝ | ∀ a, |y a| ≤ 1} = ⋂ a, {y | |y a| ≤ 1} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun a => measurableSet_le (measurable_pi_apply a).abs measurable_const

instance : IsProbabilityMeasure Mdl.{u}.law := by unfold Model.law; infer_instance

lemma law_fst : Mdl.{u}.law.map Prod.fst = PXu.{u} := by
  unfold Model.law
  exact Measure.fst_compProd _ _

lemma integral_law_fst (f : XU.{u} → ℝ) (hf : AEStronglyMeasurable f PXu.{u}) :
    ∫ ω, f ω.1 ∂Mdl.{u}.law = ∫ x, f x ∂PXu.{u} := by
  rw [← law_fst] at hf ⊢
  rw [integral_map measurable_fst.aemeasurable hf]

lemma law_fst_apply (s : Set XU.{u}) (hs : MeasurableSet s) :
    Mdl.{u}.law {ω | ω.1 ∈ s} = PXu.{u} s := by
  rw [← law_fst, Measure.map_apply measurable_fst hs]; rfl

/-- Almost surely the outcome is `yv X` and `X ∈ (0,1)`. -/
lemma ae_law_good : ∀ᵐ ω ∂Mdl.{u}.law, ω.2.1 = yv ω.1 ∧ ω.1.down ∈ Ioo (0 : ℝ) 1 := by
  have h1 : ∀ᵐ ω ∂Mdl.{u}.law, ω.2.1 = yv ω.1 := by
    have hmeas : MeasurableSet {ω : Draw XU.{u} 2 | ω.2.1 = yv ω.1} :=
      measurableSet_eq_fun (measurable_fst.comp measurable_snd) (measurable_yv.comp measurable_fst)
    unfold Model.law
    refine Measure.ae_compProd_of_ae_ae hmeas (Filter.Eventually.of_forall fun x => ?_)
    rw [Kernel.prod_apply]
    simp only [Mdl, κY, Kernel.deterministic_apply]
    have : ∀ᵐ y ∂(Measure.dirac (yv x)), y = yv x := by
      exact (ae_dirac_iff (measurableSet_eq_fun measurable_id measurable_const)).2 rfl
    have h2 := (Measure.quasiMeasurePreserving_fst (μ := Measure.dirac (yv x))
      (ν := κA x)).ae this
    exact h2
  have h2 : ∀ᵐ ω ∂Mdl.{u}.law, ω.1.down ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_iff]
    have hs : MeasurableSet {x : XU.{u} | ¬ x.down ∈ Ioo (0 : ℝ) 1} :=
      (measurableSet_Ioo.preimage measurable_down).compl
    have := law_fst_apply _ hs
    simp only [Set.mem_setOf_eq] at this
    rw [this, PXu_apply]
    simp only [PX0]
    have hpre : (ULift.up ⁻¹' {x : XU.{u} | ¬ x.down ∈ Ioo (0 : ℝ) 1}) = (Ioo (0 : ℝ) 1)ᶜ := by
      ext x; simp
    rw [hpre, Measure.restrict_apply measurableSet_Ioo.compl]
    simp
  filter_upwards [h1, h2] with ω h1 h2 using ⟨h1, h2⟩

lemma ae_sample_good (n : ℕ) : ∀ᵐ D ∂Mdl.{u}.sample n,
    ∀ i, (D i).2.1 = yv (D i).1 ∧ (D i).1.down ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : Fin n => Mdl.{u}.law) i).quasiMeasurePreserving.ae
    ae_law_good

end OPLCE
end


-- ===== from Est.lean =====
section
/-! The cross-fitted estimators of the counterexample, their mean-squared errors, the fold
assignment, and the threshold policy class with its covering numbers. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open OfflinePolicyLearning.Regret

namespace OPLCE

universe u

/-- The bias of the outcome regression at sample size `n`: `δ_n = (n+1)^{-1/8}`. -/
noncomputable def δ (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-(1 / 8 : ℝ))

lemma δ_nonneg (n : ℕ) : 0 ≤ δ n := by unfold δ; positivity

lemma δ_le_one (n : ℕ) : δ n ≤ 1 := by
  unfold δ
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
    (by norm_num)

lemma tendsto_δ_sq : Tendsto (fun n : ℕ => δ n ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => δ n) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp h1
  simpa using h2.pow 2

/-- At `n = t^8 - 1` the bias is exactly `1/t`. -/
lemma δ_at (t : ℕ) (ht : 1 ≤ t) : δ (t ^ 8 - 1) = 1 / (t : ℝ) := by
  unfold δ
  have h1 : (((t ^ 8 - 1 : ℕ) : ℝ) + 1) = (t : ℝ) ^ (8 : ℕ) := by
    have : 1 ≤ t ^ 8 := Nat.one_le_pow _ _ ht
    push_cast [Nat.cast_sub this]; ring
  rw [h1, Real.rpow_neg (by positivity)]
  have : ((t : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) = t := by
    rw [show (1 / 8 : ℝ) = ((8 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
  rw [this, one_div]

/-- The fold assignment: first half of the indices in fold `0`, second half in fold `1`. -/
def foldF (n : ℕ) (i : Fin n) : Fin 2 := if 2 * i.val < n then 0 else 1

/-- The cross-fitting scheme of the counterexample: two folds (first/second half), an outcome
regression biased by `±δ_n`, and a propensity estimate `1 + x⁻²`. -/

noncomputable def Cf : CrossFit XU.{u} 2 2 where
  fold := foldF
  μhat n _ _ x a := yv x a + (if a = 1 then δ n else -δ n)
  ehat _ _ _ x _ := 1 + (x.down⁻¹) ^ 2

lemma hfold_Cf : ∀ (n : ℕ) (k : Fin 2),
    n / 2 ≤ (Finset.univ.filter fun i : Fin n => foldF n i = k).card := by
  intro n k
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  rcases hk with rfl | rfl
  · refine Finset.le_card_of_inj_on_range (fun i => (⟨min i (n - 1), by omega⟩ : Fin n)) ?_ ?_
    · intro i hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      show (if 2 * (min i (n - 1)) < n then (0 : Fin 2) else 1) = 0
      rw [if_pos (by omega)]
    · intro i hi j hj h
      simp only [Fin.mk.injEq] at h
      omega
  · refine Finset.le_card_of_inj_on_range
      (fun i => (⟨n - 1 - min i (n - 1), by omega⟩ : Fin n)) ?_ ?_
    · intro i hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      show (if 2 * (n - 1 - min i (n - 1)) < n then (0 : Fin 2) else 1) = 1
      rw [if_neg (by omega)]
    · intro i hi j hj h
      simp only [Fin.mk.injEq] at h
      omega

lemma hμbdd_Cf : ∀ n k T x a, |Cf.{u}.μhat n k T x a| ≤ 2 := by
  intro n k T x a
  simp only [Cf]
  have h1 := abs_yv_le x a
  have h2 := δ_nonneg n
  have h3 := δ_le_one n
  have : |(if a = 1 then δ n else -δ n)| ≤ 1 := by
    split_ifs <;> simp [abs_of_nonneg h2, h3]
  calc _ ≤ |yv x a| + |(if a = 1 then δ n else -δ n)| := abs_add_le _ _
    _ ≤ 2 := by linarith

lemma hebdd_Cf : ∀ n k T x a, (1 : ℝ) ≤ Cf.{u}.ehat n k T x a := by
  intro n k T x a
  simp only [Cf]
  have := sq_nonneg (x.down⁻¹)
  linarith

lemma hμmeas_Cf : ∀ (n : ℕ) (k : Fin 2) (a : Fin 2),
    Measurable fun p : ({i : Fin n // Cf.{u}.fold n i ≠ k} → Obs XU.{u} 2) × XU.{u} =>
      Cf.{u}.μhat n k p.1 p.2 a := by
  intro n k a
  simp only [Cf]
  exact ((measurable_yv_apply a).comp measurable_snd).add measurable_const

lemma hemeas_Cf : ∀ (n : ℕ) (k : Fin 2) (a : Fin 2),
    Measurable fun p : ({i : Fin n // Cf.{u}.fold n i ≠ k} → Obs XU.{u} 2) × XU.{u} =>
      Cf.{u}.ehat n k p.1 p.2 a := by
  intro n k a
  simp only [Cf]
  exact measurable_const.add ((measurable_down.comp measurable_snd).inv.pow_const 2)

lemma mseMu_eq (n : ℕ) (k : Fin 2) (a : Fin 2) : Cf.{u}.mseMu Mdl.{u} n k a = δ n ^ 2 := by
  unfold CrossFit.mseMu
  have : ∀ (D : Fin n → Draw XU.{u} 2) (x : XU.{u}),
      (Cf.{u}.μhat n k (Cf.{u}.trainData D k) x a - Mdl.{u}.μ x a) ^ 2 = δ n ^ 2 := by
    intro D x
    simp only [Cf, μ_eq]
    split_ifs <;> ring
  simp_rw [this]
  have : IsProbabilityMeasure (Mdl.{u}.sample n) := by unfold Model.sample; infer_instance
  rw [integral_const, integral_const]
  simp only [probReal_univ, one_smul]

lemma not_integrable_ehat_err (a : Fin 2) :
    ¬ Integrable (fun x : XU.{u} => (1 + (x.down⁻¹) ^ 2 - Mdl.{u}.e x a) ^ 2) PXu.{u} := by
  intro h
  rw [integrable_PXu_iff] at h
  simp only [e_eq] at h
  have h1 : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioo (0 : ℝ) 1) := by
    refine Integrable.mono' h ?_ ?_
    · exact (measurable_id.pow_const _).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall ?_)
      rintro x ⟨hx0, hx1⟩
      rw [Real.rpow_neg_one, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hx0)]
      have hi : 1 ≤ x⁻¹ := (one_le_inv₀ hx0).2 hx1.le
      have h2 : x⁻¹ ≤ (x⁻¹) ^ 2 := by nlinarith
      nlinarith
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).1 h1
  norm_num at this

lemma mseE_eq (n : ℕ) (k : Fin 2) (a : Fin 2) : Cf.{u}.mseE Mdl.{u} n k a = 0 := by
  unfold CrossFit.mseE
  have : ∀ D : Fin n → Draw XU.{u} 2,
      ∫ x, (Cf.{u}.ehat n k (Cf.{u}.trainData D k) x a - Mdl.{u}.e x a) ^ 2 ∂Mdl.{u}.PX = 0 := by
    intro D
    exact integral_undef (not_integrable_ehat_err a)
  simp_rw [this]
  simp

/-! ### The threshold class -/

/-- Threshold policies: action `1` iff `x ≤ q`. -/
noncomputable def thr (q : ℚ) (x : XU.{u}) : Fin 2 := if x.down ≤ (q : ℝ) then 1 else 0

def Pol : Set (XU.{u} → Fin 2) := Set.range thr

lemma measurable_thr (q : ℚ) : Measurable (thr.{u} q) :=
  Measurable.ite (measurableSet_le measurable_down measurable_const) measurable_const
    measurable_const

lemma hPol : (Pol.{u}).Nonempty := ⟨thr 0, 0, rfl⟩

lemma hPmeas : ∀ π ∈ Pol.{u}, Measurable π := by
  rintro π ⟨q, rfl⟩; exact measurable_thr q

lemma hperm : ∀ (m : ℕ) (s : Fin m → Fin 2),
    MeasurableSet {x : Fin m → XU.{u} | ∃ π ∈ Pol.{u}, ∀ i, π (x i) = s i} := by
  intro m s
  have : {x : Fin m → XU.{u} | ∃ π ∈ Pol.{u}, ∀ i, π (x i) = s i} =
      ⋃ q : ℚ, ⋂ i, (fun x : Fin m → XU.{u} => thr q (x i)) ⁻¹' {s i} := by
    ext x
    simp only [Pol, Set.mem_setOf_eq, Set.mem_range, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨π, ⟨q, rfl⟩, h⟩; exact ⟨q, h⟩
    · rintro ⟨q, h⟩; exact ⟨thr q, ⟨q, rfl⟩, h⟩
  rw [this]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iInter fun i =>
    ((measurable_thr q).comp (measurable_pi_apply i)) (measurableSet_singleton _)

end OPLCE
end


-- ===== from Cov.lean =====
section
/-! Hamming covering numbers of the threshold class: `N_H(ε) ≤ ⌈1/ε⌉ + 1`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open OfflinePolicyLearning.Regret

namespace OPLCE

universe u

/-- The number of points at or below the threshold `q`. -/
noncomputable def Fq {m : ℕ} (x : Fin m → XU.{u}) (q : ℚ) : ℕ :=
  (Finset.univ.filter fun j => (x j).down ≤ (q : ℝ)).card

lemma Fq_le {m : ℕ} (x : Fin m → XU.{u}) (q : ℚ) : Fq x q ≤ m := by
  unfold Fq
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma card_ne_le {m : ℕ} (x : Fin m → XU.{u}) (q q' : ℚ) (h : q ≤ q') :
    (Finset.univ.filter fun j => thr q (x j) ≠ thr q' (x j)).card ≤ Fq x q' - Fq x q := by
  have hq : (q : ℝ) ≤ q' := by exact_mod_cast h
  have hsub2 : (Finset.univ.filter fun j => (x j).down ≤ (q : ℝ)) ⊆
      (Finset.univ.filter fun j => (x j).down ≤ (q' : ℝ)) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.trans hq
  have hsub : (Finset.univ.filter fun j => thr q (x j) ≠ thr q' (x j)) ⊆
      (Finset.univ.filter fun j => (x j).down ≤ (q' : ℝ)) \
        (Finset.univ.filter fun j => (x j).down ≤ (q : ℝ)) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hj ⊢
    unfold thr at hj
    by_cases h1 : (x j).down ≤ q
    · rw [if_pos h1, if_pos (h1.trans hq)] at hj; exact absurd rfl hj
    · by_cases h2 : (x j).down ≤ q'
      · exact ⟨h2, h1⟩
      · rw [if_neg h1, if_neg h2] at hj; exact absurd rfl hj
  refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
  rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub2]
  rfl

lemma nat_div_eq {A B m : ℕ} (hm : 0 < m) (h : A / m = B / m) : B < A + m := by
  have h1 := Nat.div_add_mod A m
  have h2 := Nat.div_add_mod B m
  have h3 := Nat.mod_lt B hm
  rw [h] at h1
  omega

lemma ham_le {m : ℕ} (hm : 0 < m) (x : Fin m → XU.{u}) (q q' : ℚ) (L : ℕ) (hL : 0 < L)
    (hbin : Fq x q * L / m = Fq x q' * L / m) :
    OfflinePolicyLearning.Regret.hammingDist x (thr q) (thr q') ≤ 1 / L := by
  set c := (Finset.univ.filter fun j => thr q (x j) ≠ thr q' (x j)).card with hc
  have hcL : c * L < m := by
    rcases le_total q q' with h | h
    · have h1 := card_ne_le x q q' h
      have h2 := nat_div_eq hm hbin
      have h3 : c * L ≤ (Fq x q' - Fq x q) * L := Nat.mul_le_mul_right _ h1
      rw [Nat.sub_mul] at h3
      omega
    · have h1 := card_ne_le x q' q h
      have hsym : (Finset.univ.filter fun j => thr q' (x j) ≠ thr q (x j)) =
          (Finset.univ.filter fun j => thr q (x j) ≠ thr q' (x j)) := by
        ext j; simp [ne_comm]
      rw [hsym] at h1
      have h2 := nat_div_eq hm hbin.symm
      have h3 : c * L ≤ (Fq x q - Fq x q') * L := Nat.mul_le_mul_right _ h1
      rw [Nat.sub_mul] at h3
      omega
  unfold OfflinePolicyLearning.Regret.hammingDist
  rw [← hc]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  rw [div_le_div_iff₀ hmR hLR, one_mul]
  exact_mod_cast hcL.le

lemma coverOn_le (ε : ℝ) (hε : 0 < ε) (m : ℕ) (hm : 1 ≤ m) (x : Fin m → XU.{u}) :
    hammingCoverNumOn ε Pol.{u} x ≤ ⌈1 / ε⌉₊ + 1 := by
  classical
  set L := ⌈1 / ε⌉₊ with hLdef
  have hL : 0 < L := Nat.ceil_pos.2 (by positivity)
  have hm0 : 0 < m := hm
  have hbinlt : ∀ q : ℚ, Fq x q * L / m < L + 1 := by
    intro q
    refine Nat.lt_succ_of_le (Nat.div_le_of_le_mul ?_)
    rw [mul_comm m L]
    exact Nat.mul_le_mul_right _ (Fq_le x q) |>.trans (le_of_eq (mul_comm _ _))
  let bin : ℚ → Fin (L + 1) := fun q => ⟨Fq x q * L / m, hbinlt q⟩
  let c : Fin (L + 1) → (XU.{u} → Fin 2) := fun b =>
    if h : ∃ q, bin q = b then thr (Classical.choose h) else thr 0
  have hεL : 1 / (L : ℝ) ≤ ε := by
    have hLR : (0 : ℝ) < L := by exact_mod_cast hL
    exact (one_div_le hLR hε).2 (Nat.le_ceil _)
  apply Nat.sInf_le
  refine ⟨c, ?_, ?_⟩
  · intro b
    simp only [c]
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨0, rfl⟩
  · rintro π ⟨q, rfl⟩
    refine ⟨bin q, ?_⟩
    have h : ∃ q', bin q' = bin q := ⟨q, rfl⟩
    have hc : c (bin q) = thr (Classical.choose h) := by simp only [c, dif_pos h]
    rw [hc]
    have hspec := Classical.choose_spec h
    have hbin : Fq x q * L / m = Fq x (Classical.choose h) * L / m := by
      have := congrArg Fin.val hspec
      exact this.symm
    exact (ham_le hm0 x q _ L hL hbin).trans hεL

lemma coverNum_le (ε : ℝ) (hε : 0 < ε) :
    hammingCoverNum ε Pol.{u} ≤ ((⌈1 / ε⌉₊ + 1 : ℕ) : ℕ∞) := by
  unfold hammingCoverNum
  refine iSup_le fun m => iSup_le fun hm => iSup_le fun x => ?_
  exact_mod_cast coverOn_le ε hε m hm x

lemma h3_Pol : ∀ ε : ℝ, 0 < ε → ε < 1 → hammingCoverNum ε Pol.{u} ≠ ⊤ ∧
    ((hammingCoverNum ε Pol.{u}).toNat : ℝ) ≤ 72 * Real.exp (1 * (1 / ε) ^ (1 / 4 : ℝ)) := by
  intro ε hε hε1
  have hle := coverNum_le ε hε
  have hne : hammingCoverNum ε Pol.{u} ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top _) hle
  refine ⟨hne, ?_⟩
  have h1 : (hammingCoverNum ε Pol.{u}).toNat ≤ ⌈1 / ε⌉₊ + 1 := by
    have := ENat.toNat_le_toNat hle (ENat.coe_ne_top _)
    rwa [ENat.toNat_coe] at this
  have h1R : ((hammingCoverNum ε Pol.{u}).toNat : ℝ) ≤ (⌈1 / ε⌉₊ : ℝ) + 1 := by
    exact_mod_cast h1
  have h2 : (⌈1 / ε⌉₊ : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hinv : 1 < 1 / ε := by rw [lt_one_div one_pos hε]; simpa using hε1
  set t : ℝ := (1 / ε) ^ (1 / 4 : ℝ) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht4 : t ^ (4 : ℕ) = 1 / ε := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hexp := Real.pow_div_factorial_le_exp t ht0 4
  rw [ht4] at hexp
  norm_num [Nat.factorial] at hexp
  rw [one_mul]
  have : 1 / ε / 24 ≤ Real.exp t := by simpa [one_div] using hexp
  nlinarith

end OPLCE
end


-- ===== from Gap.lean =====
section
open MeasureTheory ProbabilityTheory Filter Topology Set
open OfflinePolicyLearning.Regret

namespace OPLCE

universe u

lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

/-- On a draw with `Y = yv X`, the cross-fitted score prefers action `1` by at least the true
gap plus `δ_n`. -/
lemma gh_gap {n : ℕ} (D : Fin n → Draw XU.{u} 2) (i : Fin n) (hgood : (D i).2.1 = yv (D i).1) :
    yv (D i).1 1 - yv (D i).1 0 + δ n ≤ Cf.{u}.GammaHat D i 1 - Cf.{u}.GammaHat D i 0 := by
  set h : ℝ := 1 + ((D i).1.down⁻¹) ^ 2 with hh
  have h1 : 1 ≤ h := by have := sq_nonneg ((D i).1.down⁻¹); linarith
  have hδ := δ_nonneg n
  have hdiv : δ n / h ≤ δ n := div_le_self hδ h1
  have hμ : ∀ j, Cf.{u}.μhatAt D i j = yv (D i).1 j + (if j = 1 then δ n else -δ n) := fun j => rfl
  have he : ∀ j, Cf.{u}.ehatAt D i j = h := fun j => rfl
  simp only [CrossFit.GammaHat, hμ, he, obs, hgood]
  rcases fin2_cases (D i).2.2 with hA | hA
  · rw [hA]
    simp only [if_true, show ((0 : Fin 2) = 1) = False by decide, if_false]
    have : (yv (D i).1 0 - (yv (D i).1 0 + -δ n)) / h = δ n / h := by ring
    rw [this]
    linarith
  · rw [hA]
    simp only [if_true, show ((1 : Fin 2) = 0) = False by decide,
      show ((0 : Fin 2) = 1) = False by decide, if_false]
    have : (yv (D i).1 1 - (yv (D i).1 1 + δ n)) / h = -(δ n / h) := by ring
    rw [this]
    linarith

/-- On a draw with `Y = yv X`, the oracle score is `yv X`. -/
lemma gamma_eq {n : ℕ} (D : Fin n → Draw XU.{u} 2) (i : Fin n) (hgood : (D i).2.1 = yv (D i).1)
    (j : Fin 2) : Mdl.{u}.Γ (obs (D i)) j = yv (D i).1 j := by
  simp only [Model.Γ, obs, μ_eq, hgood, sub_self, zero_div, ite_self, add_zero]

lemma thr_one {x : XU.{u}} (hx : x.down ∈ Ioo (0 : ℝ) 1) : thr 1 x = 1 := by
  unfold thr; rw [if_pos (by push_cast; exact hx.2.le)]

lemma thr_zero {x : XU.{u}} (hx : x.down ∈ Ioo (0 : ℝ) 1) : thr 0 x = 0 := by
  unfold thr; rw [if_neg (by push_cast; exact not_le.2 hx.1)]

/-- For the two policies "always 1" and "always 0" on `(0,1)`, the cross-fitted value difference
overshoots the oracle one by at least `δ_n`. -/
lemma delta_gap {n : ℕ} (hn : 1 ≤ n) (D : Fin n → Draw XU.{u} 2)
    (hgood : ∀ i, (D i).2.1 = yv (D i).1 ∧ (D i).1.down ∈ Ioo (0 : ℝ) 1) :
    δ n ≤ Cf.{u}.Δhat D (thr 1) (thr 0) - Mdl.{u}.Δtilde D (thr 1) (thr 0) := by
  have hrw : Cf.{u}.Δhat D (thr 1) (thr 0) - Mdl.{u}.Δtilde D (thr 1) (thr 0) =
      (1 / n : ℝ) * ∑ i, ((Cf.{u}.GammaHat D i 1 - Cf.{u}.GammaHat D i 0) -
        (Mdl.{u}.Γ (obs (D i)) 1 - Mdl.{u}.Γ (obs (D i)) 0)) := by
    simp only [CrossFit.Δhat, CrossFit.Qhat, Model.Δtilde, Model.Qtilde]
    rw [← mul_sub, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [thr_one (hgood i).2, thr_zero (hgood i).2]
  rw [hrw]
  have hterm : ∀ i, δ n ≤ (Cf.{u}.GammaHat D i 1 - Cf.{u}.GammaHat D i 0) -
      (Mdl.{u}.Γ (obs (D i)) 1 - Mdl.{u}.Γ (obs (D i)) 0) := by
    intro i
    have := gh_gap D i (hgood i).1
    rw [gamma_eq D i (hgood i).1, gamma_eq D i (hgood i).1]
    linarith
  have hsum : (n : ℝ) * δ n ≤ ∑ i, ((Cf.{u}.GammaHat D i 1 - Cf.{u}.GammaHat D i 0) -
      (Mdl.{u}.Γ (obs (D i)) 1 - Mdl.{u}.Γ (obs (D i)) 0)) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    simpa using this
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hnR]
  linarith

end OPLCE

namespace OPLCE

universe v

instance (n : ℕ) : IsProbabilityMeasure (Mdl.{v}.sample n) := by
  unfold Model.sample; infer_instance

lemma sqrt_ge_t (t : ℕ) (ht : 2 ≤ t) : (t : ℝ) ≤ Real.sqrt ((t ^ 8 - 1 : ℕ) : ℝ) := by
  have h1 : 1 ≤ t ^ 8 := Nat.one_le_pow _ _ (by omega)
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have h2 : ((t ^ 8 - 1 : ℕ) : ℝ) = (t : ℝ) ^ 8 - 1 := by push_cast [Nat.cast_sub h1]; ring
  rw [h2]
  apply Real.le_sqrt_of_sq_le
  have h4 : (4 : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
  have : (t : ℝ) ^ 8 = ((t : ℝ) ^ 2) ^ 4 := by ring
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) h4 3]

/-- In the counterexample, at `n = t^8 - 1` the Lemma-3 event has probability one. -/
lemma l3_event (t : ℕ) (ht : 2 ≤ t) :
    1 ≤ Mdl.{v}.sample (t ^ 8 - 1) {D | ∃ πa ∈ Pol.{v}, ∃ πb ∈ Pol.{v},
      1 / Real.sqrt ((t ^ 8 - 1 : ℕ) : ℝ) ≤ |Cf.{v}.Δhat D πa πb - Mdl.{v}.Δtilde D πa πb|} := by
  have hn : 1 ≤ t ^ 8 - 1 := by
    have : 2 ^ 8 ≤ t ^ 8 := Nat.pow_le_pow_left ht 8
    omega
  have hδ : δ (t ^ 8 - 1) = 1 / (t : ℝ) := δ_at t (by omega)
  have htR : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hs : 1 / Real.sqrt ((t ^ 8 - 1 : ℕ) : ℝ) ≤ 1 / (t : ℝ) :=
    one_div_le_one_div_of_le htR (sqrt_ge_t t ht)
  have hae : ∀ᵐ D ∂Mdl.{v}.sample (t ^ 8 - 1), D ∈ {D | ∃ πa ∈ Pol.{v}, ∃ πb ∈ Pol.{v},
      1 / Real.sqrt ((t ^ 8 - 1 : ℕ) : ℝ) ≤ |Cf.{v}.Δhat D πa πb - Mdl.{v}.Δtilde D πa πb|} := by
    filter_upwards [ae_sample_good (t ^ 8 - 1)] with D hD
    refine ⟨thr 1, ⟨1, rfl⟩, thr 0, ⟨0, rfl⟩, ?_⟩
    have hg := delta_gap hn D hD
    rw [hδ] at hg
    have hpos : 0 ≤ Cf.{v}.Δhat D (thr 1) (thr 0) - Mdl.{v}.Δtilde D (thr 1) (thr 0) :=
      le_trans (by positivity) hg
    rw [abs_of_nonneg hpos]
    linarith
  calc (1 : ENNReal) = Mdl.{v}.sample (t ^ 8 - 1) Set.univ := measure_univ.symm
    _ ≤ _ := measure_mono_ae (hae.mono fun D hD _ => hD)

end OPLCE
end


-- ===== from Argmax.lean =====
section
/-! The empirical maximizer of `Q̂` in the counterexample, and its regret. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open OfflinePolicyLearning.Regret

namespace OPLCE

universe u

lemma exists_argmax {n : ℕ} (D : Fin n → Draw XU.{u} 2) :
    ∃ π ∈ Pol.{u}, ∀ π' ∈ Pol.{u}, Cf.{u}.Qhat D π' ≤ Cf.{u}.Qhat D π := by
  set F : (Fin n → Fin 2) → ℝ := fun s => (1 / n : ℝ) * ∑ i, Cf.{u}.GammaHat D i (s i)
  have hsub : Cf.{u}.Qhat D '' Pol.{u} ⊆ Set.range F := by
    rintro _ ⟨π, _, rfl⟩; exact ⟨fun i => π (D i).1, rfl⟩
  have hfin := (Set.finite_range F).subset hsub
  have hne : (Cf.{u}.Qhat D '' Pol.{u}).Nonempty := hPol.image _
  obtain ⟨v, ⟨π0, hπ0, rfl⟩, hv⟩ := Set.exists_max_image _ id hfin hne
  exact ⟨π0, hπ0, fun π' hπ' => hv _ ⟨π', hπ', rfl⟩⟩

/-- An empirical maximizer of `Q̂` over the threshold class. -/
noncomputable def πhat (n : ℕ) (D : Fin n → Draw XU.{u} 2) : XU.{u} → Fin 2 :=
  Classical.choose (exists_argmax D)

lemma πhat_mem (n : ℕ) (D : Fin n → Draw XU.{u} 2) : πhat n D ∈ Pol.{u} :=
  (Classical.choose_spec (exists_argmax D)).1

lemma πhat_max (n : ℕ) (D : Fin n → Draw XU.{u} 2) :
    ∀ π ∈ Pol.{u}, Cf.{u}.Qhat D π ≤ Cf.{u}.Qhat D (πhat n D) :=
  (Classical.choose_spec (exists_argmax D)).2

lemma pt_diff {n : ℕ} (D : Fin n → Draw XU.{u} 2) (i : Fin n)
    (hgi : (D i).2.1 = yv (D i).1 ∧ (D i).1.down ∈ Ioo (0 : ℝ) 1) (θ q' : ℚ)
    (hθq : (θ : ℝ) < q') (hq : (q' : ℝ) < δ n) :
    0 ≤ Cf.{u}.GammaHat D i (thr q' (D i).1) - Cf.{u}.GammaHat D i (thr θ (D i).1) ∧
    ((θ : ℝ) < (D i).1.down → (D i).1.down ≤ q' →
      0 < Cf.{u}.GammaHat D i (thr q' (D i).1) - Cf.{u}.GammaHat D i (thr θ (D i).1)) := by
  have hgap := gh_gap D i hgi.1
  have hg : yv (D i).1 1 - yv (D i).1 0 = -(D i).1.down := by
    simp [yv, g_eq hgi.2]
  by_cases h1 : (D i).1.down ≤ θ
  · have h2 : (D i).1.down ≤ q' := h1.trans hθq.le
    have e1 : thr q' (D i).1 = 1 := by unfold thr; rw [if_pos h2]
    have e2 : thr θ (D i).1 = 1 := by unfold thr; rw [if_pos h1]
    rw [e1, e2, sub_self]
    exact ⟨le_rfl, fun h => absurd h (not_lt.2 h1)⟩
  · by_cases h2 : (D i).1.down ≤ q'
    · have e1 : thr q' (D i).1 = 1 := by unfold thr; rw [if_pos h2]
      have e2 : thr θ (D i).1 = 0 := by unfold thr; rw [if_neg h1]
      rw [e1, e2]
      have : 0 < Cf.{u}.GammaHat D i 1 - Cf.{u}.GammaHat D i 0 := by linarith
      exact ⟨this.le, fun _ _ => this⟩
    · have e1 : thr q' (D i).1 = 0 := by unfold thr; rw [if_neg h2]
      have e2 : thr θ (D i).1 = 0 := by unfold thr; rw [if_neg h1]
      rw [e1, e2, sub_self]
      exact ⟨le_rfl, fun _ h => absurd h h2⟩

/-- If some sample point lies below `δ_n`, every maximizing threshold lies above it. -/
lemma argmax_ge {n : ℕ} (hn : 1 ≤ n) (D : Fin n → Draw XU.{u} 2)
    (hgood : ∀ i, (D i).2.1 = yv (D i).1 ∧ (D i).1.down ∈ Ioo (0 : ℝ) 1) (j : Fin n)
    (hj : (D j).1.down < δ n) (θ : ℚ)
    (hmax : ∀ π ∈ Pol.{u}, Cf.{u}.Qhat D π ≤ Cf.{u}.Qhat D (thr θ)) :
    (D j).1.down ≤ θ := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨q', hq1, hq2⟩ := exists_rat_btwn hj
  have hle := hmax (thr q') ⟨q', rfl⟩
  have hθq : (θ : ℝ) < q' := hlt.trans hq1
  have hpos : 0 < ∑ i, (Cf.{u}.GammaHat D i (thr q' (D i).1) -
      Cf.{u}.GammaHat D i (thr θ (D i).1)) := by
    refine Finset.sum_pos' (fun i _ => (pt_diff D i (hgood i) θ q' hθq hq2).1) ?_
    exact ⟨j, Finset.mem_univ _, (pt_diff D j (hgood j) θ q' hθq hq2).2 hlt hq1.le⟩
  have hdiff : Cf.{u}.Qhat D (thr q') - Cf.{u}.Qhat D (thr θ) = (1 / n : ℝ) *
      ∑ i, (Cf.{u}.GammaHat D i (thr q' (D i).1) - Cf.{u}.GammaHat D i (thr θ (D i).1)) := by
    simp only [CrossFit.Qhat]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hnR : (0 : ℝ) < 1 / n := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have := mul_pos hnR hpos
  linarith

/-! ### Policy values and regret -/

lemma Q_thr (q : ℚ) :
    Mdl.{u}.Q (thr q) = ∫ x in Ioo (0 : ℝ) 1, (if x ≤ q then -x else 0) := by
  unfold Model.Q
  have h1 : ∫ ω, ω.2.1 (thr q ω.1) ∂Mdl.{u}.law = ∫ ω, yv ω.1 (thr q ω.1) ∂Mdl.{u}.law :=
    integral_congr_ae (ae_law_good.mono fun ω h => by simp only [h.1])
  have hm : Measurable fun x : XU.{u} => yv x (thr q x) := by
    have : (fun x : XU.{u} => yv x (thr q x)) =
        fun x => if x.down ≤ (q : ℝ) then yv x 1 else yv x 0 := by
      funext x; unfold thr; split_ifs <;> rfl
    rw [this]
    exact Measurable.ite (measurableSet_le measurable_down measurable_const)
      (measurable_yv_apply 1) (measurable_yv_apply 0)
  rw [h1, integral_law_fst (fun x => yv x (thr q x)) hm.aestronglyMeasurable, integral_PXu]
  unfold PX0
  refine setIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
  by_cases hq : x ≤ (q : ℝ)
  · simp [yv, thr, hq, g_eq hx]
  · simp [yv, thr, hq]

lemma Q_thr_le (q : ℚ) : Mdl.{u}.Q (thr q) ≤ 0 := by
  rw [Q_thr]
  refine setIntegral_nonpos measurableSet_Ioo fun x hx => ?_
  split_ifs
  · linarith [hx.1]
  · exact le_rfl

lemma Q_thr_zero : Mdl.{u}.Q (thr 0) = 0 := by
  rw [Q_thr]
  have : ∫ x in Ioo (0 : ℝ) 1, (if x ≤ ((0 : ℚ) : ℝ) then -x else 0) =
      ∫ x in Ioo (0 : ℝ) 1, (0 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioo fun x hx => by
      rw [if_neg (by push_cast; exact not_le.2 hx.1)]
  rw [this]; simp

lemma integral_Ioo_id (a : ℝ) (ha : 0 ≤ a) : ∫ x in Ioo (0 : ℝ) a, x = a ^ 2 / 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha, integral_id]
  ring

/-- A threshold at or above `a ∈ (0,1)` has regret at least `a²/2`. -/
lemma regret_ge (θ : ℚ) (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (haθ : a ≤ θ) :
    a ^ 2 / 2 ≤ Mdl.{u}.regret Pol.{u} (thr θ) := by
  unfold Model.regret
  have hbdd : BddAbove (Set.range fun π' : Pol.{u} => Mdl.{u}.Q π'.1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨π', q, rfl⟩, rfl⟩
    exact Q_thr_le q
  have hsup : Mdl.{u}.Q (thr 0) ≤ ⨆ π' : Pol.{u}, Mdl.{u}.Q π'.1 :=
    le_ciSup (f := fun π' : Pol.{u} => Mdl.{u}.Q π'.1) hbdd ⟨thr 0, 0, rfl⟩
  rw [Q_thr_zero] at hsup
  have hQ : Mdl.{u}.Q (thr θ) ≤ -(a ^ 2 / 2) := by
    rw [Q_thr]
    have hint1 : IntegrableOn (fun x : ℝ => if x ≤ θ then -x else 0) (Ioo (0 : ℝ) 1) := by
      refine Measure.integrableOn_of_bounded (M := 1) (by simp) ?_ ?_
      · exact (Measurable.ite (measurableSet_le measurable_id measurable_const)
          measurable_neg measurable_const).aestronglyMeasurable
      · refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall ?_)
        rintro x ⟨hx0, hx1⟩
        split_ifs
        · rw [norm_neg, Real.norm_eq_abs, abs_of_pos hx0]; exact hx1.le
        · simp
    have hint2 : IntegrableOn (fun x : ℝ => -(Ioo (0 : ℝ) a).indicator id x) (Ioo (0 : ℝ) 1) := by
      refine Measure.integrableOn_of_bounded (M := 1) (by simp) ?_ ?_
      · exact ((measurable_id.indicator measurableSet_Ioo).neg).aestronglyMeasurable
      · refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall ?_)
        rintro x ⟨hx0, hx1⟩
        rw [norm_neg]
        by_cases hx : x ∈ Ioo (0 : ℝ) a
        · rw [indicator_of_mem hx, id, Real.norm_eq_abs, abs_of_pos hx0]; exact hx1.le
        · rw [indicator_of_notMem hx]; simp
    have hmono := setIntegral_mono_on hint1 hint2 measurableSet_Ioo (fun x hx => by
      by_cases hxa : x ∈ Ioo (0 : ℝ) a
      · rw [indicator_of_mem hxa, id, if_pos (hxa.2.le.trans haθ)]
      · rw [indicator_of_notMem hxa, neg_zero]
        split_ifs
        · linarith [hx.1]
        · exact le_rfl)
    refine hmono.trans (le_of_eq ?_)
    rw [integral_neg, integral_indicator measurableSet_Ioo, Measure.restrict_restrict
      measurableSet_Ioo, Set.inter_eq_left.2 (Ioo_subset_Ioo le_rfl ha1.le)]
    simp only [id]
    rw [integral_Ioo_id a ha0.le]
  linarith

end OPLCE
end


-- ===== from Final.lean =====
section
/-! Probability that some sample point falls in `(δ_n/2, δ_n)`, and the regret event. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open OfflinePolicyLearning.Regret

namespace OPLCE

universe u

lemma law_miss (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Mdl.{u}.law {w | w.1.down ∉ Ioo a b} = ENNReal.ofReal (1 - (b - a)) := by
  have hs : MeasurableSet {x : XU.{u} | x.down ∉ Ioo a b} :=
    (measurableSet_Ioo.preimage measurable_down).compl
  have := law_fst_apply _ hs
  simp only [Set.mem_setOf_eq] at this
  rw [this, PXu_apply]
  have hpre : (ULift.up ⁻¹' {x : XU.{u} | x.down ∉ Ioo a b}) = (Ioo a b)ᶜ := by ext x; simp
  rw [hpre, prob_compl_eq_one_sub measurableSet_Ioo]
  unfold PX0
  rw [Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_left.2 (Ioo_subset_Ioo ha hb), Real.volume_Ioo,
    ENNReal.ofReal_sub _ (by linarith : 0 ≤ b - a), ENNReal.ofReal_one]

lemma sample_miss (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Mdl.{u}.sample n {D | ∀ j, (D j).1.down ∉ Ioo a b} =
      ENNReal.ofReal ((1 - (b - a)) ^ n) := by
  have hset : {D : Fin n → Draw XU.{u} 2 | ∀ j, (D j).1.down ∉ Ioo a b} =
      Set.pi Set.univ (fun _ => {w : Draw XU.{u} 2 | w.1.down ∉ Ioo a b}) := by
    ext D; simp
  rw [hset]
  unfold Model.sample
  rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    law_miss a b ha hab hb, ENNReal.ofReal_pow (by linarith)]

lemma real_miss_le (t : ℕ) (ht : 2 ≤ t) :
    (1 - (1 / (t : ℝ) - 1 / (2 * t))) ^ (t ^ 8 - 1) ≤ 1 / 4 := by
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have htpos : (0 : ℝ) < t := by linarith
  set y : ℝ := 1 / (2 * t) with hy
  have hyeq : 1 / (t : ℝ) - 1 / (2 * t) = y := by rw [hy]; field_simp; ring
  rw [hyeq]
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by rw [hy, div_le_one (by positivity)]; linarith
  have h1 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
  have hm : (2 : ℝ) ≤ y * ((t ^ 8 - 1 : ℕ) : ℝ) := by
    have h1' : 1 ≤ t ^ 8 := Nat.one_le_pow _ _ (by omega)
    rw [Nat.cast_sub h1', hy]
    push_cast
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    have : (t : ℝ) ^ 8 = (t : ℝ) * (t : ℝ) ^ 7 := by ring
    have h7 : (2 : ℝ) ^ 7 ≤ (t : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) htR 7
    nlinarith
  calc (1 - y) ^ (t ^ 8 - 1) ≤ Real.exp (-y) ^ (t ^ 8 - 1) :=
        pow_le_pow_left₀ (by linarith) h1 _
    _ = Real.exp (-(y * ((t ^ 8 - 1 : ℕ) : ℝ))) := by
        rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
    _ ≤ 1 / 4 := by
        rw [Real.exp_neg, one_div]
        apply inv_anti₀ (by norm_num)
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith

/-- The regret event of the counterexample at `n = t^8 - 1`: if `τ < 1/(8t²)`, the probability
that the regret of `π̂` exceeds `τ` is large. -/
lemma main_event (t : ℕ) (ht : 2 ≤ t) (τ : ℝ) (hτ : τ < 1 / (8 * (t : ℝ) ^ 2)) :
    1 ≤ Mdl.{u}.sample (t ^ 8 - 1) {D | τ < Mdl.{u}.regret Pol.{u} (πhat (t ^ 8 - 1) D)} +
      ENNReal.ofReal (1 / 4) := by
  set n := t ^ 8 - 1 with hndef
  have hn : 1 ≤ n := by
    have : 2 ^ 8 ≤ t ^ 8 := Nat.pow_le_pow_left ht 8
    omega
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have htpos : (0 : ℝ) < t := by linarith
  have hδ : δ n = 1 / (t : ℝ) := δ_at t (by omega)
  set a : ℝ := 1 / (2 * t) with ha
  set b : ℝ := 1 / (t : ℝ) with hb
  have ha0 : 0 < a := by positivity
  have hab : a ≤ b := by rw [ha, hb]; gcongr; linarith
  have hb1 : b ≤ 1 := by rw [hb, div_le_one htpos]; linarith
  set E2 := {D : Fin n → Draw XU.{u} 2 | ∃ j, (D j).1.down ∈ Ioo a b}
  have hE2c : E2ᶜ = {D : Fin n → Draw XU.{u} 2 | ∀ j, (D j).1.down ∉ Ioo a b} := by
    ext D; simp [E2]
  have hmiss : Mdl.{u}.sample n E2ᶜ ≤ ENNReal.ofReal (1 / 4) := by
    rw [hE2c, sample_miss n a b ha0.le hab hb1]
    exact ENNReal.ofReal_le_ofReal (real_miss_le t ht)
  have hsub : ∀ᵐ D ∂Mdl.{u}.sample n,
      D ∈ E2 → D ∈ {D | τ < Mdl.{u}.regret Pol.{u} (πhat n D)} := by
    filter_upwards [ae_sample_good n] with D hD hE
    obtain ⟨j, hj⟩ := hE
    obtain ⟨θ, hθ⟩ := πhat_mem n D
    have hmax := πhat_max n D
    rw [← hθ] at hmax ⊢
    have hjb : (D j).1.down < δ n := by rw [hδ]; exact hj.2
    have hge := argmax_ge hn D hD j hjb θ hmax
    have haθ : a ≤ (θ : ℝ) := hj.1.le.trans hge
    have hreg := regret_ge θ a ha0 (hab.trans_lt (lt_of_le_of_ne hb1 (by
      rw [hb]; intro h; field_simp at h; linarith))) haθ
    have : a ^ 2 / 2 = 1 / (8 * (t : ℝ) ^ 2) := by rw [ha]; field_simp; ring
    show τ < _
    linarith
  calc (1 : ENNReal) = Mdl.{u}.sample n Set.univ := measure_univ.symm
    _ = Mdl.{u}.sample n (E2 ∪ E2ᶜ) := by rw [Set.union_compl_self]
    _ ≤ Mdl.{u}.sample n E2 + Mdl.{u}.sample n E2ᶜ := measure_union_le _ _
    _ ≤ _ := add_le_add (measure_mono_ae (hsub.mono fun D h hD => h hD)) hmiss

end OPLCE
end


open MeasureTheory ProbabilityTheory Filter Topology
open OfflinePolicyLearning.Regret

theorem solution : ¬ (∀ {X : Type} [MeasurableSpace X] {d : ℕ}
    (M : Model X d)
    (η : ℝ) (hη : 0 < η) (hover : ∀ x a, η ≤ M.e x a)
    (B : ℝ) (hB : ∀ x, ∀ᵐ y ∂(M.κY x), ∀ a, |y a| ≤ B)
    (K : ℕ) (hK : 2 ≤ K) (C : CrossFit X d K)
    (hfold : ∀ (n : ℕ) (k : Fin K), n / K ≤ (Finset.univ.filter fun i : Fin n => C.fold n i = k).card)
    (h2 : ∀ (k : Fin K) (a : Fin d),
      Tendsto (fun n : ℕ => (n : ℝ) * (C.mseMu M n k a * C.mseE M n k a)) atTop (𝓝 0))
    (h2μ : ∀ (k : Fin K) (a : Fin d), Tendsto (fun n : ℕ => C.mseMu M n k a) atTop (𝓝 0))
    (h2e : ∀ (k : Fin K) (a : Fin d), Tendsto (fun n : ℕ => C.mseE M n k a) atTop (𝓝 0))
    (Bhat ηhat : ℝ) (hηhat : 0 < ηhat)
    (hμbdd : ∀ n k T x a, |C.μhat n k T x a| ≤ Bhat)
    (hebdd : ∀ n k T x a, ηhat ≤ C.ehat n k T x a)
    (hμmeas : ∀ (n : ℕ) (k : Fin K) (a : Fin d),
      Measurable fun p : ({i : Fin n // C.fold n i ≠ k} → Obs X d) × X => C.μhat n k p.1 p.2 a)
    (hemeas : ∀ (n : ℕ) (k : Fin K) (a : Fin d),
      Measurable fun p : ({i : Fin n // C.fold n i ≠ k} → Obs X d) × X => C.ehat n k p.1 p.2 a)
    (Pol : Set (X → Fin d)) (hPol : Pol.Nonempty) (hPmeas : ∀ π ∈ Pol, Measurable π)
    (hperm : ∀ (m : ℕ) (s : Fin m → Fin d),
      MeasurableSet {x : Fin m → X | ∃ π ∈ Pol, ∀ i, π (x i) = s i})
    (Cc Dc ω : ℝ) (hCc : 0 < Cc) (hDc : 0 < Dc) (hω : 0 < ω) (hω' : ω < 1 / 2)
    (h3 : ∀ ε : ℝ, 0 < ε → ε < 1 → hammingCoverNum ε Pol ≠ ⊤ ∧
      ((hammingCoverNum ε Pol).toNat : ℝ) ≤ Cc * Real.exp (Dc * (1 / ε) ^ ω))
    (πhat : (n : ℕ) → (Fin n → Draw X d) → X → Fin d)
    (hmem : ∀ n D, πhat n D ∈ Pol)
    (hmax : ∀ n D, ∀ π ∈ Pol, C.Qhat D π ≤ C.Qhat D (πhat n D)),
    ∀ ε : ℝ, 0 < ε → ∃ Mc : ℝ, 0 < Mc ∧ ∃ N : ℕ, ∀ n ≥ N,
      M.sample n {D | Mc * (entropyIntegral Pol).toReal * Real.sqrt (M.Vstar Pol / n) <
        M.regret Pol (πhat n D)} ≤ ENNReal.ofReal ε) := by
  intro h
  obtain ⟨Mc, hMc, N, hN⟩ := h OPLCE.Mdl (1 / 2) (by norm_num) (fun x a => by rw [OPLCE.e_eq]) 1
    OPLCE.hB_Mdl 2 le_rfl OPLCE.Cf OPLCE.hfold_Cf
    (fun k a => by simp only [OPLCE.mseE_eq, mul_zero]; exact tendsto_const_nhds)
    (fun k a => by simp only [OPLCE.mseMu_eq]; exact OPLCE.tendsto_δ_sq)
    (fun k a => by simp only [OPLCE.mseE_eq]; exact tendsto_const_nhds)
    2 1 one_pos OPLCE.hμbdd_Cf OPLCE.hebdd_Cf OPLCE.hμmeas_Cf OPLCE.hemeas_Cf OPLCE.Pol
    OPLCE.hPol OPLCE.hPmeas OPLCE.hperm 72 1 (1 / 4) (by norm_num) one_pos (by norm_num)
    (by norm_num) OPLCE.h3_Pol OPLCE.πhat OPLCE.πhat_mem OPLCE.πhat_max (1 / 4) (by norm_num)
  set κ : ℝ := (entropyIntegral OPLCE.Pol).toReal with hκ
  set V : ℝ := OPLCE.Mdl.Vstar OPLCE.Pol with hV
  set c : ℝ := Mc * κ * Real.sqrt |V| with hc
  have hκ0 : 0 ≤ κ := ENNReal.toReal_nonneg
  have hc0 : 0 ≤ c := by positivity
  set t : ℕ := N + 2 + ⌈16 * c⌉₊ with ht
  have ht2 : 2 ≤ t := by omega
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht2
  have htpos : (0 : ℝ) < t := by linarith
  have h16 : 16 * c < (t : ℝ) ^ 2 := by
    have h1 : 16 * c ≤ (⌈16 * c⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈16 * c⌉₊ : ℝ) + 2 ≤ t := by rw [ht]; push_cast; linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
    nlinarith
  set n : ℕ := t ^ 8 - 1 with hn
  have h1 : 1 ≤ t ^ 8 := Nat.one_le_pow _ _ (by omega)
  have hNn : N ≤ n := by
    have := Nat.le_self_pow (by norm_num : (8 : ℕ) ≠ 0) t
    omega
  have hnR : (n : ℝ) = (t : ℝ) ^ 8 - 1 := by rw [hn]; push_cast [Nat.cast_sub h1]; ring
  have hn4 : (t : ℝ) ^ 8 / 4 ≤ n := by
    rw [hnR]
    have : (2 : ℝ) ^ 8 ≤ (t : ℝ) ^ 8 := pow_le_pow_left₀ (by norm_num) htR 8
    linarith
  have hsqrt : (t : ℝ) ^ 4 / 2 ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hτ : Mc * κ * Real.sqrt (V / n) < 1 / (8 * (t : ℝ) ^ 2) := by
    have hs1 : Real.sqrt (V / n) ≤ Real.sqrt |V| / Real.sqrt n := by
      rw [← Real.sqrt_div (abs_nonneg V)]
      apply Real.sqrt_le_sqrt
      apply div_le_div_of_nonneg_right (le_abs_self V) (by positivity)
    have hsn : 0 < Real.sqrt n := lt_of_lt_of_le (by positivity) hsqrt
    have hs2 : Real.sqrt |V| / Real.sqrt n ≤ Real.sqrt |V| / ((t : ℝ) ^ 4 / 2) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hsqrt
    have hMk : 0 ≤ Mc * κ := by positivity
    calc Mc * κ * Real.sqrt (V / n) ≤ Mc * κ * (Real.sqrt |V| / ((t : ℝ) ^ 4 / 2)) :=
          mul_le_mul_of_nonneg_left (hs1.trans hs2) hMk
      _ = 2 * c / (t : ℝ) ^ 4 := by rw [hc]; field_simp
      _ < 1 / (8 * (t : ℝ) ^ 2) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          have ht2' : (0 : ℝ) < (t : ℝ) ^ 2 := by positivity
          nlinarith
  have hev := OPLCE.main_event t ht2 _ hτ
  have hle := hN n hNn
  have h3 : (1 : ENNReal) ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) :=
    hev.trans (add_le_add hle le_rfl)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] at h3
  have h4 : ENNReal.ofReal (1 / 4 + 1 / 4) < 1 := ENNReal.ofReal_lt_one.2 (by norm_num)
  exact absurd h3 (not_le.2 h4)
