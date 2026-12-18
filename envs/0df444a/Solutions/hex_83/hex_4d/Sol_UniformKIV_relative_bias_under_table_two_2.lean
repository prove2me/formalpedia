-- Prove2me | solution 2 for UniformKIV.relative_bias_under_table_two
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:56:51.390513+00:00
-- url     : https://prove2.me/submissions/749421ea-0524-4d1b-9034-7484a2007f2e

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory
open UniformKIV

private noncomputable def model : KIVModel Bool Bool ℝ ℝ where
  ψ := fun _ => 1
  ϕ := fun z => if z then 1 else 0
  P := Measure.dirac (false,false,1)
  h0 := 1

private lemma dense_span_one {s : Set ℝ} (h : 1 ∈ s) :
    Dense (Submodule.span ℝ s : Set ℝ) := by
  have hone := Submodule.subset_span h (R := ℝ)
  have ht : Submodule.span ℝ s = ⊤ := by
    apply top_unique
    intro x _
    simpa using (Submodule.span ℝ s).smul_mem x hone
  simp [ht]

private lemma standing_model : Standing model 1 1 1 := by
  refine ⟨inferInstanceAs (IsProbabilityMeasure (Measure.dirac _)),measurable_const,
    Measurable.of_discrete,by norm_num,by norm_num,by norm_num,fun _ => by simp [model],
    ?_,dense_span_one ⟨false,rfl⟩,dense_span_one ⟨true,rfl⟩,?_,?_⟩
  · intro z; cases z <;> simp [model]
  · simp [model,resid,Real.inner_apply]
  · have he : resid model =ᵐ[model.P] (0 : Bool × Bool × ℝ → ℝ) := by
      simp [Filter.EventuallyEq,model,resid,Real.inner_apply]
    filter_upwards [condExp_congr_ae (m := zSigma) he] with x hx
    simpa using hx

private lemma s_model : S model = 0 := by
  simp [S,model,outer]

private lemma t_model : T model = 1 := by
  have hle : (zSigma (𝒵 := Bool) (𝒳 := Bool)) ≤ (inferInstance : MeasurableSpace (Bool × Bool × ℝ)) := measurable_fst.comap_le
  have hC : cme model = fun _ => (1:ℝ) := by
    letI : IsProbabilityMeasure model.P := inferInstanceAs (IsProbabilityMeasure (Measure.dirac _))
    exact condExp_const hle _
  unfold T
  rw [hC]
  ext
  simp [model,outer,Real.inner_apply]

private lemma pow_zero_id (x : ℝ) : rpowApply (1 : ℝ →L[ℝ] ℝ) 0 x = x := by
  obtain ⟨s,b,-⟩ := exists_hilbertBasis ℝ ℝ
  have he : ∃ (s : Set ℝ) (b : HilbertBasis s ℝ ℝ), ∀ i : s,
      (1 : ℝ →L[ℝ] ℝ) (b i) = ⟪b i, (1 : ℝ →L[ℝ] ℝ) (b i)⟫_ℝ • b i := by
    refine ⟨s,b,fun i => ?_⟩
    simp [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one]
  unfold rpowApply
  rw [dif_pos he]
  simpa only [Real.rpow_zero,one_mul,HilbertBasis.repr_apply_apply] using
    (he.choose_spec.choose.hasSum_repr x).tsum_eq

open Filter Topology
theorem solution : ¬ (∀ {𝒵 𝒳 Hx Hz : Type} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar : ℝ) (hM : Standing M κx κz σbar)
    (α : ℝ) (w0 : Hx) (hA1 : SourceCond M α w0) (β r : ℝ) (hA2 : LinkCond M β r)
    (ρ ι : ℝ) (hρ : 1 < ρ) (hi : 0 < ι) (hi' : ι ≤ 1)
    (μ lam : ℕ → ℝ) (hμ : ∀ n, 0 < μ n) (hμl : ∀ n, μ n ≤ lam n)
    (hl1 : ∀ n, lam n ≤ 1) (hreg : ∀ n, lam n = μ n ^ ι)
    (hstrict : ∀ᶠ n : ℕ in atTop, μ n ^ β * r < lam n ^ ((1:ℝ)/2))
    (ε K : ℝ) (hε : 0 < ε) (hK : 0 < K)
    (hwin : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1+ε) ≤ K*lam n^(-(ρ+2*α))),
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      Real.sqrt n * ‖hml M (μ n) (lam n) - M.h0‖ / lam n ^ (-ρ/2) ≤ C * (n:ℝ)^(-ε/2)) := by
  intro claim
  let l := fun n : ℕ => ((max 1 (n:ℝ)) ^ (-(1/2):ℝ))
  have hp (n : ℕ) : 0 < l n := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left ..)) _
  have hone (x : ℝ) : rpowApply (1 : ℝ →L[ℝ] ℝ) 1 x = x := by
    unfold rpowApply
    split
    next he =>
      let b := he.choose_spec.choose
      change (∑' i, (⟪b i,b i⟫_ℝ ^ (1:ℝ) * ⟪b i,x⟫_ℝ) • b i) = x
      convert! (b.hasSum_repr x).tsum_eq using 2
      funext i
      rw [HilbertBasis.repr_apply_apply,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one]
      norm_num
    next hn =>
      exfalso; apply hn
      obtain ⟨s,b,_⟩ := exists_hilbertBasis ℝ ℝ
      exact ⟨s,b,fun i => by simp [b.orthonormal.norm_eq_one]⟩
  have src : SourceCond model 1 1 := ⟨by norm_num,le_rfl,by rw [t_model,hone]; rfl⟩
  have link : LinkCond model 1 0 := ⟨by norm_num,le_rfl,le_rfl,fun x g => by simp [s_model]⟩
  obtain ⟨C,hC,hb⟩ := claim model 1 1 1 standing_model 1 1 src 1 0 link 2 1 (by norm_num)
    (by norm_num) le_rfl l l hp (fun _ => le_rfl)
    (fun n => Real.rpow_le_one_of_one_le_of_nonpos (le_max_left ..) (by norm_num))
    (fun _ => (Real.rpow_one _).symm) (Filter.Eventually.of_forall fun n => by simpa using Real.rpow_pos_of_pos (hp n) ((1:ℝ)/2))
    1 1 (by norm_num) (by norm_num) (by
      filter_upwards [Filter.eventually_ge_atTop (1:ℕ)] with n hn
      dsimp [l]; rw [max_eq_right (by exact_mod_cast hn),← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num)
  have hlim := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/2:ℝ))).comp tendsto_natCast_atTop_atTop
  have hb' := (tendsto_const_nhds (x:=C)).mul hlim
  have hh := hb'.eventually_lt_const (show C*0 < 1 by simp)
  obtain ⟨n,hr,hn,hh⟩ := (hb.and ((Filter.eventually_ge_atTop (1:ℕ)).and hh)).exists
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hml' : hml model (l n) (l n) = 0 := by simp [hml,Tmu,s_model]
  rw [hml'] at hr
  change Real.sqrt n * ‖(0:ℝ)-1‖ / (l n)^(-(2:ℝ)/2) ≤ C*(n:ℝ)^(-(1:ℝ)/2) at hr
  dsimp [l] at hr
  rw [max_eq_right hn',← Real.rpow_mul (Nat.cast_nonneg _),Real.sqrt_eq_rpow] at hr
  norm_num only [zero_sub,norm_neg,norm_one,mul_one,show -(1/2:ℝ)*(-2/2)=1/2 by norm_num,
    div_self (Real.rpow_pos_of_pos (by linarith : 0 < (n:ℝ)) _).ne'] at hr
  exact (not_lt_of_ge hr) (by simpa [neg_div] using hh)
