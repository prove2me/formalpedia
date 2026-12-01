-- Prove2me | solution 1 for OAI.DefocusingNLS.spectral_eventually_simple
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T04:53:25.82005+00:00
-- url     : https://prove2.me/submissions/f1875f1c-e35d-452c-a9da-d2f56bb4a4cb

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Sequences

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCompactKernelLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Normalized kernel vectors persist under operator-norm convergence to a compact operator. -/

open Set Filter Topology
namespace DefocusingNLS

theorem compact_kernel_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : ℕ → E →L[ℂ] E) (K₀ : E →L[ℂ] E)
    (hK : Tendsto K atTop (𝓝 K₀)) (hc : IsCompactOperator K₀)
    (v : ℕ → E) (hv : ∀ n, ‖v n‖=1) (he : ∀ n, K n (v n)=v n) :
    ∃ v₀ : E, ‖v₀‖=1 ∧ K₀ v₀=v₀ := by
  have hb (n : ℕ) : v n ∈ Metric.closedBall (0 : E) 1 := by
    simpa only [Metric.mem_closedBall,dist_zero_right,hv n] using (le_refl (1 : ℝ))
  have hcomp := hc.isCompact_closure_image_closedBall 1
  obtain ⟨v₀,_,φ,hφ,ht⟩ := hcomp.tendsto_subseq
    (fun n => subset_closure (mem_image_of_mem K₀ (hb n)))
  have hzero : Tendsto (fun n => v n-K₀ (v n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => ‖K n-K₀‖)
    · intro n
      have hn := (K n-K₀).le_opNorm (v n)
      simpa only [FunLike.coe_sub,Pi.sub_apply,he n,hv n,mul_one] using hn
    · have hconst : Tendsto (fun _ : ℕ => K₀) atTop (𝓝 K₀) := tendsto_const_nhds
      simpa only [sub_self,norm_zero] using (hK.sub hconst).norm
  have ht' : Tendsto (fun n => v (φ n)) atTop (𝓝 v₀) := by
    have hs := (hzero.comp hφ.tendsto_atTop).add ht
    simpa only [Function.comp_def,sub_add_cancel,zero_add] using hs
  have hn : ‖v₀‖=1 := by
    apply tendsto_nhds_unique ht'.norm
    simpa only [hv] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  have hfix : K₀ v₀=v₀ :=
    tendsto_nhds_unique (K₀.continuous.continuousAt.tendsto.comp ht') ht
  exact ⟨v₀,hn,hfix⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSimpleKernelEstimate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The estimate on a fixed complement of a simple compact-pencil kernel.
This is the quantitative input for excluding nearby additional roots. -/

open Set Filter Topology
namespace DefocusingNLS

theorem compact_approximate_kernel_limit {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : E →L[ℂ] E) (hK : IsCompactOperator K) (v : ℕ → E)
    (hv : ∀ n, ‖v n‖ = 1) (he : Tendsto (fun n => v n - K (v n)) atTop (𝓝 0)) :
    ∃ v₀ : E, ‖v₀‖ = 1 ∧ K v₀ = v₀ ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => v (φ n)) atTop (𝓝 v₀) := by
  have hb (n : ℕ) : v n ∈ Metric.closedBall (0 : E) 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, hv n] using (le_refl (1 : ℝ))
  have hcomp := hK.isCompact_closure_image_closedBall 1
  obtain ⟨v₀, _, φ, hφ, ht⟩ := hcomp.tendsto_subseq
    (fun n => subset_closure (mem_image_of_mem K (hb n)))
  have ht' : Tendsto (fun n => v (φ n)) atTop (𝓝 v₀) := by
    have hs := (he.comp hφ.tendsto_atTop).add ht
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using hs
  have hn : ‖v₀‖ = 1 := by
    apply tendsto_nhds_unique ht'.norm
    simpa only [hv] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  have hfix : K v₀ = v₀ :=
    tendsto_nhds_unique (K.continuous.continuousAt.tendsto.comp ht') ht
  exact ⟨v₀, hn, hfix, φ, hφ, ht'⟩

theorem compact_simple_kernel_estimate {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : E →L[ℂ] E) (hK : IsCompactOperator K) (v : E)
    (L : E →L[ℂ] ℂ) (hLv : L v ≠ 0)
    (hker : ∀ u : E, K u = u → ∃ a : ℂ, u = a • v) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : E, L u = 0 → c * ‖u‖ ≤ ‖u - K u‖ := by
  by_contra hfail
  push Not at hfail
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε] <;> positivity
  choose u hu using fun n => hfail (ε n) (hε n)
  have hu0 (n : ℕ) : u n ≠ 0 := by
    intro h
    have hh := (hu n).2
    simp [h] at hh
  have hun (n : ℕ) : ‖u n‖ ≠ 0 := norm_ne_zero_iff.mpr (hu0 n)
  let w := fun n => ((‖u n‖ : ℂ)⁻¹) • u n
  have hw (n : ℕ) : ‖w n‖ = 1 := by
    dsimp [w]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (hun n)]
  have hLw (n : ℕ) : L (w n) = 0 := by
    dsimp only [w]
    rw [map_smul, (hu n).1, smul_zero]
  have hres (n : ℕ) : ‖w n - K (w n)‖ ≤ ε n := by
    have hn : 0 < ‖u n‖ := norm_pos_iff.mpr (hu0 n)
    have hid : w n - K (w n) = ((‖u n‖ : ℂ)⁻¹) • (u n - K (u n)) := by
      simp only [w, map_smul, smul_sub]
    rw [hid, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hn.le]
    calc
      ‖u n‖⁻¹ * ‖u n - K (u n)‖ ≤ ‖u n‖⁻¹ * (ε n * ‖u n‖) :=
        mul_le_mul_of_nonneg_left (hu n).2.le (inv_nonneg.mpr hn.le)
      _ = ε n := by field_simp
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun n : ℕ => by simp only [le_add_iff_nonneg_right] <;> norm_num)
        tendsto_natCast_atTop_atTop
    simpa only [ε, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp ht
  obtain ⟨v₀, hv₀, hfix, φ, _hφ, ht⟩ := compact_approximate_kernel_limit K hK w hw
    (squeeze_zero_norm hres hεlim)
  have hL₀ : L v₀ = 0 := by
    apply tendsto_nhds_unique (L.continuous.continuousAt.tendsto.comp ht)
    change Tendsto (fun n => L (w (φ n))) atTop (𝓝 (0 : ℂ))
    simpa only [hLw] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
  obtain ⟨a, ha⟩ := hker v₀ hfix
  have ha0 : a = 0 := by
    rw [ha, map_smul, smul_eq_mul] at hL₀
    exact (mul_eq_zero.mp hL₀).resolve_right hLv
  rw [ha, ha0, zero_smul, norm_zero] at hv₀
  norm_num at hv₀

theorem kernel_complement_perturbation_estimate {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K₀ K : E →L[ℂ] E) (L : E →L[ℂ] ℂ) (c : ℝ)
    (hbase : ∀ u : E, L u = 0 → c * ‖u‖ ≤ ‖u - K₀ u‖)
    (hK : ‖K - K₀‖ ≤ c / 2) (u : E) (hu : L u = 0) :
    c / 2 * ‖u‖ ≤ ‖u - K u‖ := by
  have hb := hbase u hu
  have hop := (K - K₀).le_opNorm u
  have he : u - K₀ u = (u - K u) + (K - K₀) u := by
    simp only [sub_apply]
    abel
  have ht := norm_add_le (u - K u) ((K - K₀) u)
  rw [← he] at ht
  have hm := mul_le_mul_of_nonneg_right hK (norm_nonneg u)
  linarith

theorem kernel_unique_with_normalization {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : E →L[ℂ] E) (L : E →L[ℂ] ℂ) (c : ℝ) (hc : 0 < c)
    (hbound : ∀ u : E, L u = 0 → c * ‖u‖ ≤ ‖u - K u‖)
    (u v : E) (hu : K u = u) (hv : K v = v) (hL : L u = L v) : u = v := by
  have hzero : L (u - v) = 0 := by rw [map_sub, hL, sub_self]
  have hh := hbound (u - v) hzero
  rw [map_sub, hu, hv, sub_self, norm_zero] at hh
  have hn : ‖u - v‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCompactForcedLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded solutions of compact equations converge when their forcing does.
This also applies to divided differences of normalized pencil eigenvectors. -/

open Set Filter Topology
namespace DefocusingNLS

theorem compact_forced_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : E →L[ℂ] E) (hK : IsCompactOperator K) (v : ℕ → E)
    (M : ℝ) (hM : ∀ n, ‖v n‖ ≤ M) (f : E)
    (hf : Tendsto (fun n => v n - K (v n)) atTop (𝓝 f)) :
    ∃ v₀ : E, v₀ - K v₀ = f ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => v (φ n)) atTop (𝓝 v₀) := by
  have hb (n : ℕ) : v n ∈ Metric.closedBall (0 : E) M := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hM n
  have hcomp := hK.isCompact_closure_image_closedBall M
  obtain ⟨w₀, _, φ, hφ, ht⟩ := hcomp.tendsto_subseq
    (fun n => subset_closure (mem_image_of_mem K (hb n)))
  have hv : Tendsto (fun n => v (φ n)) atTop (𝓝 (f + w₀)) := by
    have hh := (hf.comp hφ.tendsto_atTop).add ht
    simpa only [Function.comp_def, sub_add_cancel] using hh
  have he : (f + w₀) - K (f + w₀) = f :=
    tendsto_nhds_unique (hv.sub (K.continuous.continuousAt.tendsto.comp hv))
      (hf.comp hφ.tendsto_atTop)
  exact ⟨f + w₀, he, φ, hφ, hv⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCompactChainLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Divided differences of normalized pencil eigenvectors produce an actual
first chain in the compact limit. -/

open Set Filter Topology
namespace DefocusingNLS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem compact_variable_forced_limit (K : ℕ → E →L[ℂ] E) (K₀ : E →L[ℂ] E)
    (hK : Tendsto K atTop (𝓝 K₀)) (hc : IsCompactOperator K₀)
    (v : ℕ → E) (M : ℝ) (hM : ∀ n, ‖v n‖ ≤ M) (f : E)
    (hf : Tendsto (fun n => v n - K n (v n)) atTop (𝓝 f)) :
    ∃ v₀ : E, v₀ - K₀ v₀ = f ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => v (φ n)) atTop (𝓝 v₀) := by
  have hsmall : Tendsto (fun n => (K n - K₀) (v n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => ‖K n - K₀‖ * M)
    · intro n
      exact ((K n - K₀).le_opNorm (v n)).trans
        (mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _))
    · have hn : Tendsto (fun n => ‖K n - K₀‖) atTop (𝓝 0) := by
        simpa only [sub_self, norm_zero] using (hK.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => K₀) atTop (𝓝 K₀))).norm
      simpa only [zero_mul] using hn.mul_const M
  apply compact_forced_limit K₀ hc v M hM f
  have hh := hf.add hsmall
  convert hh using 1
  · funext n
    simp only [sub_apply]
    abel
  · simp only [add_zero]

theorem compact_complement_forced_limit (K : ℕ → E →L[ℂ] E) (K₀ : E →L[ℂ] E)
    (hK : Tendsto K atTop (𝓝 K₀)) (hc : IsCompactOperator K₀)
    (L : E →L[ℂ] ℂ) (c : ℝ) (hpos : 0 < c)
    (hbase : ∀ u : E, L u = 0 → c * ‖u‖ ≤ ‖u - K₀ u‖)
    (hclose : ∀ n, ‖K n - K₀‖ ≤ c / 2)
    (v : ℕ → E) (hL : ∀ n, L (v n) = 0) (f : E)
    (hf : Tendsto (fun n => v n - K n (v n)) atTop (𝓝 f)) :
    ∃ v₀ : E, L v₀ = 0 ∧ v₀ - K₀ v₀ = f := by
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto _ hf).exists_norm_le
  have hv (n : ℕ) : ‖v n‖ ≤ M / (c / 2) := by
    apply (le_div_iff₀ (half_pos hpos)).mpr
    calc
      ‖v n‖ * (c / 2) = c / 2 * ‖v n‖ := mul_comm _ _
      _ ≤ ‖v n - K n (v n)‖ :=
        kernel_complement_perturbation_estimate K₀ (K n) L c hbase (hclose n) (v n) (hL n)
      _ ≤ M := hM _ (mem_range_self n)
  obtain ⟨v₀, he, φ, _hφ, ht⟩ := compact_variable_forced_limit K K₀ hK hc v _ hv f hf
  refine ⟨v₀, ?_, he⟩
  apply tendsto_nhds_unique (L.continuous.continuousAt.tendsto.comp ht)
  change Tendsto (fun n => L (v (φ n))) atTop (𝓝 (0 : ℂ))
  simpa only [hL] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCompactJordanLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A sequence of normalized first chains would yield a first chain for
the limiting compact pencil. -/

open Filter Topology
namespace DefocusingNLS
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem compact_pencil_no_jordan_sequence
    (K D : ℕ → E →L[ℂ] E) (K₀ D₀ : E →L[ℂ] E)
    (hK : Tendsto K atTop (𝓝 K₀)) (hc : IsCompactOperator K₀)
    (hD : Tendsto D atTop (𝓝 D₀)) (L : E →L[ℂ] ℂ)
    (c : ℝ) (hpos : 0 < c)
    (hbase : ∀ u : E, L u=0 → c * ‖u‖ ≤ ‖u-K₀ u‖)
    (hclose : ∀ n, ‖K n-K₀‖ ≤ c/2)
    (u v : ℕ → E) (u₀ : E) (hlim : Tendsto u atTop (𝓝 u₀))
    (hu : ∀ n, K n (u n)=u n) (hnorm : ∀ n, L (u n)=1)
    (hchain : ∀ n, v n-K n (v n)=D n (u n))
    (hno : ∀ w : E, w-K₀ w ≠ D₀ u₀) : False := by
  let w := fun n => v n-L (v n) • u n
  have hwL (n : ℕ) : L (w n)=0 := by
    simp only [w,map_sub,map_smul,hnorm,smul_eq_mul,mul_one,sub_self]
  have hw (n : ℕ) : w n-K n (w n)=D n (u n) := by
    calc
      w n-K n (w n) = v n-K n (v n) := by
        simp only [w,map_sub,map_smul,hu]
        abel
      _ = D n (u n) := hchain n
  have hf : Tendsto (fun n => w n-K n (w n)) atTop (𝓝 (D₀ u₀)) := by
    simp only [hw]
    exact (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := E) (F := E)).continuous.continuousAt.tendsto.comp
      (hD.prodMk_nhds hlim)
  obtain ⟨w₀,_,he⟩ := compact_complement_forced_limit K K₀ hK hc L c hpos hbase hclose w hwL (D₀ u₀) hf
  exact hno w₀ he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNonzeroKernelLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Normalize an eventual sequence of nonzero kernels before taking its compact limit. -/

open Filter Topology
namespace DefocusingNLS
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem compact_kernel_limit_of_eventually_nonzero
    (K : ℕ → E →L[ℂ] E) (K₀ : E →L[ℂ] E)
    (hK : Tendsto K atTop (𝓝 K₀)) (hc : IsCompactOperator K₀)
    (v : ℕ → E) (hv : ∀ᶠ n in atTop, K n (v n)=v n ∧ v n ≠ 0) :
    ∃ v₀ : E, ‖v₀‖=1 ∧ K₀ v₀=v₀ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hv
  let w := fun n => ((‖v (n+N)‖ : ℂ)⁻¹) • v (n+N)
  have hne (n : ℕ) : ‖v (n+N)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (hN (n+N) (Nat.le_add_left N n)).2
  have hw (n : ℕ) : ‖w n‖=1 := by
    dsimp [w]
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (hne n)]
  have he (n : ℕ) : K (n+N) (w n)=w n := by
    dsimp [w]
    rw [map_smul,(hN (n+N) (Nat.le_add_left N n)).1]
  exact compact_kernel_limit (fun n => K (n+N)) K₀
    (hK.comp (tendsto_add_atTop_nat N)) hc w hw he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNormalizedKernelLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Normalization by a fixed functional converts the complement estimate
into convergence of the perturbed kernel vector. -/

open Filter Topology
namespace DefocusingNLS
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem spectral_normalized_kernel_distance
    (K₀ K : E →L[ℂ] E) (L : E →L[ℂ] ℂ) (c : ℝ) (hc : 0 < c)
    (hbase : ∀ w : E, L w=0 → c * ‖w‖ ≤ ‖w-K₀ w‖)
    (hclose : ‖K-K₀‖ ≤ c/2) (u v : E)
    (hu : K₀ u=u) (hv : K v=v) (hL : L v=L u) :
    ‖v-u‖ ≤ (‖K-K₀‖ * ‖u‖)/(c/2) := by
  have hw : L (v-u)=0 := by rw [map_sub,hL,sub_self]
  have hb := kernel_complement_perturbation_estimate K₀ K L c hbase hclose (v-u) hw
  have he : (v-u)-K (v-u)=(K-K₀) u := by
    simp only [map_sub,sub_apply,hu,hv]
    abel
  rw [he] at hb
  apply (le_div_iff₀ (half_pos hc)).mpr
  exact (mul_comm _ _).trans_le (hb.trans ((K-K₀).le_opNorm u))

theorem spectral_normalized_kernel_tendsto
    (K : ℕ → E →L[ℂ] E) (K₀ : E →L[ℂ] E)
    (hK : Tendsto K atTop (𝓝 K₀)) (L : E →L[ℂ] ℂ) (c : ℝ) (hc : 0 < c)
    (hbase : ∀ w : E, L w=0 → c * ‖w‖ ≤ ‖w-K₀ w‖)
    (hclose : ∀ n, ‖K n-K₀‖ ≤ c/2) (u : E) (v : ℕ → E)
    (hu : K₀ u=u) (hv : ∀ n, K n (v n)=v n) (hL : ∀ n, L (v n)=L u) :
    Tendsto v atTop (𝓝 u) := by
  have hn : Tendsto (fun n => ‖K n-K₀‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using
      (hK.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => K₀) atTop (𝓝 K₀))).norm
  have hb : Tendsto (fun n => (‖K n-K₀‖ * ‖u‖)/(c/2)) atTop (𝓝 0) := by
    simpa only [zero_mul,zero_div] using (hn.mul_const ‖u‖).div_const (c/2)
  have ht : Tendsto (fun n => v n-u) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => spectral_normalized_kernel_distance K₀ (K n) L c hc
      hbase (hclose n) u (v n) hu (hv n) (hL n)) hb
  simpa only [sub_add_cancel,zero_add] using ht.add_const u

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralKernelNormalization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Nearby nonzero kernel vectors admit the fixed functional normalization. -/

namespace DefocusingNLS
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem spectral_kernel_functional_ne_zero (K₀ K : E →L[ℂ] E)
    (L : E →L[ℂ] ℂ) (c : ℝ) (hc : 0 < c)
    (hbase : ∀ w : E, L w=0 → c * ‖w‖ ≤ ‖w-K₀ w‖)
    (hclose : ‖K-K₀‖ ≤ c/2) (v : E) (hv : K v=v) (hv₀ : v ≠ 0) : L v ≠ 0 := by
  intro hL
  have hb := kernel_complement_perturbation_estimate K₀ K L c hbase hclose v hL
  rw [hv,sub_self,norm_zero] at hb
  have hp := mul_pos (half_pos hc) (norm_pos_iff.mpr hv₀)
  exact (not_le_of_gt hp) hb

theorem spectral_normalize_kernel (K : E →L[ℂ] E) (L : E →L[ℂ] ℂ)
    (v : E) (hv : K v=v) (hL : L v ≠ 0) :
    K ((L v)⁻¹ • v)=(L v)⁻¹ • v ∧ L ((L v)⁻¹ • v)=1 := by
  constructor
  · rw [map_smul,hv]
  · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hL]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPerturbedKernelLine
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The fixed-complement estimate preserves a one-dimensional kernel. -/

namespace DefocusingNLS
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem spectral_kernel_line_of_close (K₀ K : E →L[ℂ] E)
    (L : E →L[ℂ] ℂ) (c : ℝ) (hc : 0 < c)
    (hbase : ∀ w : E, L w=0 → c * ‖w‖ ≤ ‖w-K₀ w‖)
    (hclose : ‖K-K₀‖ ≤ c/2) (u v : E) (hu : K u=u) (hne : u ≠ 0) (hv : K v=v) :
    ∃ a : ℂ, v=a • u := by
  have hLu := spectral_kernel_functional_ne_zero K₀ K L c hc hbase hclose u hu hne
  let a : ℂ := L v / L u
  have hnorm : L (a • u)=L v := by
    rw [map_smul,smul_eq_mul]
    exact div_mul_cancel₀ (L v) hLu
  have hfix : K (a • u)=a • u := by rw [map_smul,hu]
  refine ⟨a,?_⟩
  exact (kernel_unique_with_normalization K L (c/2) (half_pos hc)
    (fun w hw => kernel_complement_perturbation_estimate K₀ K L c hbase hclose w hw)
    (a • u) v hfix hv hnorm).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralEventualKernelLine
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A simple compact limiting kernel bounds all sufficiently late kernel dimensions. -/

open Filter Topology
namespace DefocusingNLS
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem spectral_eventually_kernel_line
    (K : ℕ → E →L[ℂ] E) (K₀ : E →L[ℂ] E)
    (hK : Tendsto K atTop (𝓝 K₀)) (hcompact : IsCompactOperator K₀)
    (hker : ∀ u₀ : E, u₀ ≠ 0 → K₀ u₀=u₀ →
      ∀ w : E, K₀ w=w → ∃ a : ℂ, w=a • u₀) :
    ∀ᶠ n in atTop, ∀ u v : E, K n u=u → u ≠ 0 → K n v=v → ∃ a : ℂ, v=a • u := by
  classical
  by_contra h
  have hbad : ∃ᶠ n in atTop, ∃ u v : E,
      K n u=u ∧ u ≠ 0 ∧ K n v=v ∧ ¬ ∃ a : ℂ, v=a • u := by
    apply (not_eventually.mp h).mono
    intro n hn
    simpa only [not_forall,_root_.not_imp,exists_prop] using hn
  obtain ⟨s,hs,hbad⟩ := exists_seq_forall_of_frequently hbad
  choose u v hu hne hv hnot using hbad
  have hKs := hK.comp hs
  obtain ⟨u₀,hnorm,hfix⟩ := compact_kernel_limit_of_eventually_nonzero
    (fun n => K (s n)) K₀ hKs hcompact u (Eventually.of_forall fun n => ⟨hu n,hne n⟩)
  have hu₀ : u₀ ≠ 0 := by
    intro he
    rw [he,norm_zero] at hnorm
    norm_num at hnorm
  obtain ⟨L,_hLn,hLu⟩ := exists_dual_vector ℂ u₀ (by rw [hnorm]; norm_num)
  have hL₀ : L u₀=1 := by simpa [hnorm] using hLu
  obtain ⟨c,hc,hbase⟩ := compact_simple_kernel_estimate K₀ hcompact u₀ L
    (by rw [hL₀]; norm_num) (hker u₀ hu₀ hfix)
  have hclose := (tendsto_iff_norm_sub_tendsto_zero.mp hKs).eventually
    (gt_mem_nhds (half_pos hc))
  obtain ⟨n,hn⟩ := hclose.exists
  exact hnot n (spectral_kernel_line_of_close K₀ (K (s n)) L c hc hbase hn.le
    (u n) (v n) (hu n) (hne n) (hv n))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHolomorphicDifference
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Locally uniform holomorphic convergence supplies the derivative convergence
needed for moving spectral divided differences. -/

open Set Filter Topology
namespace DefocusingNLS
variable {E : Type*} [NormedAddCommGroup E]

theorem spectral_locallyUniform_joint_tendsto
    (F : ℕ → ℂ → E) (f : ℂ → E) (U : Set ℂ) (hU : IsOpen U)
    (hF : TendstoLocallyUniformlyOn F f atTop U)
    (z : ℂ) (hz : z ∈ U) (hf : ContinuousAt f z) :
    Tendsto (fun p : ℕ × ℂ => F p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (f z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlocal := (tendstoLocallyUniformlyOn_iff_filter.mp hF) z hz
  rw [hU.nhdsWithin_eq hz] at hlocal
  have herror := Metric.tendstoUniformlyOnFilter_iff.mp hlocal (ε/2) (half_pos hε)
  have hp : Tendsto (fun p : ℕ × ℂ => f p.2) (atTop ×ˢ 𝓝 z) (𝓝 (f z)) :=
    hf.tendsto.comp tendsto_snd
  have hcont := Metric.tendsto_nhds.mp hp (ε/2) (half_pos hε)
  filter_upwards [herror,hcont] with p he hc
  have hc' : dist (f p.2) (f z) < ε/2 := hc
  calc
    dist (F p.1 p.2) (f z) ≤ dist (F p.1 p.2) (f p.2) + dist (f p.2) (f z) :=
      dist_triangle _ _ _
    _ < ε/2+ε/2 := add_lt_add (by simpa only [dist_comm] using he) hc'
    _ = ε := add_halves ε

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSimpleLimitNoJordan
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! First analytic chains cannot persist near a simple limiting root. -/

open Set Filter Topology
namespace DefocusingNLS
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem spectral_simple_limit_no_jordan
    (F : ℕ → ℂ → E →L[ℂ] E) (f : ℂ → E →L[ℂ] E)
    (U : Set ℂ) (hU : IsOpen U)
    (hF : TendstoLocallyUniformlyOn F f atTop U)
    (hd : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) U)
    (z : ℂ) (hz : z ∈ U) (hcompact : IsCompactOperator (f z))
    (x : ℕ → ℂ) (hx : Tendsto x atTop (𝓝 z)) (u v : ℕ → E)
    (hu : ∀ᶠ n in atTop, F n (x n) (u n)=u n ∧ u n ≠ 0)
    (hv : ∀ᶠ n in atTop, v n-F n (x n) (v n)=deriv (F n) (x n) (u n))
    (hker : ∀ u₀ : E, u₀ ≠ 0 → f z u₀=u₀ →
      ∀ w : E, f z w=w → ∃ a : ℂ, w=a • u₀)
    (hno : ∀ u₀ : E, u₀ ≠ 0 → f z u₀=u₀ →
      ∀ w : E, w-f z w ≠ deriv f z u₀) : False := by
  have hdf := hF.differentiableOn hd hU
  have hj := spectral_locallyUniform_joint_tendsto F f U hU hF z hz
    (hdf.differentiableAt (hU.mem_nhds hz)).continuousAt
  have hK := hj.comp (tendsto_id.prodMk hx)
  have hdj := spectral_locallyUniform_joint_tendsto (fun n => deriv (F n)) (deriv f)
    U hU (hF.deriv hd hU) z hz ((hdf.deriv hU).continuousOn.continuousAt (hU.mem_nhds hz))
  have hD := hdj.comp (tendsto_id.prodMk hx)
  obtain ⟨u₀,hnorm,hfix⟩ := compact_kernel_limit_of_eventually_nonzero
    (fun n => F n (x n)) (f z) hK hcompact u hu
  have hu₀ : u₀ ≠ 0 := by
    intro he
    rw [he,norm_zero] at hnorm
    norm_num at hnorm
  obtain ⟨L,_hLnorm,hLu⟩ := exists_dual_vector ℂ u₀ (by rw [hnorm]; norm_num)
  have hL₀ : L u₀=1 := by simpa [hnorm] using hLu
  obtain ⟨c,hc,hbase⟩ := compact_simple_kernel_estimate (f z) hcompact u₀ L
    (by rw [hL₀]; norm_num) (hker u₀ hu₀ hfix)
  have heK : ∀ᶠ n in atTop, ‖F n (x n)-f z‖ ≤ c/2 :=
    ((tendsto_iff_norm_sub_tendsto_zero.mp hK).eventually
      (gt_mem_nhds (half_pos hc))).mono (fun _ h => h.le)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (heK.and (hu.and hv))
  let k := fun n => n+N
  have hk : Tendsto k atTop atTop := tendsto_add_atTop_nat N
  have hg (n : ℕ) := hN (n+N) (Nat.le_add_left N n)
  have hLn (n : ℕ) : L (u (k n)) ≠ 0 :=
    spectral_kernel_functional_ne_zero (f z) _ L c hc hbase (hg n).1 _
      (hg n).2.1.1 (hg n).2.1.2
  let a := fun n => (L (u (k n)))⁻¹ • u (k n)
  let b := fun n => (L (u (k n)))⁻¹ • v (k n)
  have ha (n : ℕ) : F (k n) (x (k n)) (a n)=a n ∧ L (a n)=1 :=
    spectral_normalize_kernel _ L _ (hg n).2.1.1 (hLn n)
  have halim : Tendsto a atTop (𝓝 u₀) :=
    spectral_normalized_kernel_tendsto (fun n => F (k n) (x (k n))) (f z)
      (hK.comp hk) L c hc hbase (fun n => (hg n).1) u₀ a hfix
      (fun n => (ha n).1) (fun n => (ha n).2.trans hL₀.symm)
  have hb (n : ℕ) : b n-F (k n) (x (k n)) (b n)=deriv (F (k n)) (x (k n)) (a n) := by
    dsimp only [a,b]
    rw [map_smul,map_smul,← smul_sub,(hg n).2.2]
  exact compact_pencil_no_jordan_sequence (fun n => F (k n) (x (k n)))
    (fun n => deriv (F (k n)) (x (k n))) (f z) (deriv f z)
    (hK.comp hk) hcompact (hD.comp hk) L c hc hbase (fun n => (hg n).1)
    a b u₀ halim (fun n => (ha n).1) (fun n => (ha n).2) hb (hno u₀ hu₀ hfix)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralEventualNoJordan
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The compact no-chain limit gives an eventual exclusion of every first chain. -/

open Set Filter Topology
namespace DefocusingNLS
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem spectral_eventually_no_jordan
    (F : ℕ → ℂ → E →L[ℂ] E) (f : ℂ → E →L[ℂ] E)
    (U : Set ℂ) (hU : IsOpen U)
    (hF : TendstoLocallyUniformlyOn F f atTop U)
    (hd : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) U)
    (z : ℂ) (hz : z ∈ U) (hcompact : IsCompactOperator (f z))
    (x : ℕ → ℂ) (hx : Tendsto x atTop (𝓝 z))
    (hker : ∀ u₀ : E, u₀ ≠ 0 → f z u₀=u₀ →
      ∀ w : E, f z w=w → ∃ a : ℂ, w=a • u₀)
    (hno : ∀ u₀ : E, u₀ ≠ 0 → f z u₀=u₀ →
      ∀ w : E, w-f z w ≠ deriv f z u₀) :
    ∀ᶠ n in atTop, ∀ u v : E, F n (x n) u=u → u ≠ 0 →
      v-F n (x n) v ≠ deriv (F n) (x n) u := by
  classical
  by_contra h
  have hbad : ∃ᶠ n in atTop, ∃ u v : E,
      F n (x n) u=u ∧ u ≠ 0 ∧ v-F n (x n) v=deriv (F n) (x n) u := by
    apply (not_eventually.mp h).mono
    intro n hn
    simpa only [not_forall,_root_.not_imp,not_not,exists_prop] using hn
  obtain ⟨s,hs,hbad⟩ := exists_seq_forall_of_frequently hbad
  choose u v hu hne hv using hbad
  have hFs : TendstoLocallyUniformlyOn (fun n => F (s n)) f atTop U := by
    intro V hV w hw
    obtain ⟨S,hS,hFS⟩ := hF V hV w hw
    exact ⟨S,hS,hs.eventually hFS⟩
  exact spectral_simple_limit_no_jordan (fun n => F (s n)) f U hU hFs (hs.eventually hd)
    z hz hcompact (fun n => x (s n)) (hx.comp hs) u v
    (Eventually.of_forall (fun n => ⟨hu n,hne n⟩)) (Eventually.of_forall hv) hker hno

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralEventualSimple
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Geometric and analytic simplicity persist near a simple compact limiting pencil. -/

open Set Filter Topology
namespace DefocusingNLS
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem spectral_eventually_simple_oai
    (F : ℕ → ℂ → E →L[ℂ] E) (f : ℂ → E →L[ℂ] E)
    (U : Set ℂ) (hU : IsOpen U)
    (hF : TendstoLocallyUniformlyOn F f atTop U)
    (hd : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) U)
    (z : ℂ) (hz : z ∈ U) (hcompact : IsCompactOperator (f z))
    (x : ℕ → ℂ) (hx : Tendsto x atTop (𝓝 z))
    (hker : ∀ u₀ : E, u₀ ≠ 0 → f z u₀=u₀ →
      ∀ w : E, f z w=w → ∃ a : ℂ, w=a • u₀)
    (hno : ∀ u₀ : E, u₀ ≠ 0 → f z u₀=u₀ →
      ∀ w : E, w-f z w ≠ deriv f z u₀) :
    ∀ᶠ n in atTop,
      (∀ u v : E, F n (x n) u=u → u ≠ 0 → F n (x n) v=v → ∃ a : ℂ, v=a • u) ∧
      (∀ u v : E, F n (x n) u=u → u ≠ 0 →
        v-F n (x n) v ≠ deriv (F n) (x n) u) := by
  have hj := spectral_locallyUniform_joint_tendsto F f U hU hF z hz
    ((hF.differentiableOn hd hU).differentiableAt (hU.mem_nhds hz)).continuousAt
  exact (spectral_eventually_kernel_line (fun n => F n (x n)) (f z)
    (hj.comp (tendsto_id.prodMk hx)) hcompact hker).and
    (spectral_eventually_no_jordan F f U hU hF hd z hz hcompact x hx hker hno)

end DefocusingNLS

end OAI
end

theorem solution.{u_1} : type_of% @OAI.DefocusingNLS.spectral_eventually_simple_oai.{u_1} := @OAI.DefocusingNLS.spectral_eventually_simple_oai.{u_1}
