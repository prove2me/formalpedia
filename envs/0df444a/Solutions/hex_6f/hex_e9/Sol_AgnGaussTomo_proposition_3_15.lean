-- Prove2me | solution 1 for AgnGaussTomo.proposition_3_15
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-09T02:01:04.965352+00:00
-- url     : https://prove2.me/submissions/2187cff6-d348-4bc0-b09a-8b246f5aef38

import Mathlib
import Definitions.hex_e0.hex_db.Def_AgnGaussTomo_optG
import Definitions.hex_63.hex_e9.Def_AgnGaussTomo_fobj
import Theorems.hex_a4.hex_bd.Thm_AgnGaussTomo_lemma_2_7
import Theorems.hex_66.hex_7d.Thm_AgnGaussTomo_trace_dist_pure_reference
import Theorems.hex_f2.hex_ed.Thm_AgnGaussTomo_pure_reference_infidelity_estimates
import Theorems.hex_e5.hex_ad.Thm_BosonicLearn_vacuum_isGaussianState
import Theorems.hex_40.hex_70.Thm_BosonicLearn_traceDist_triangle
import Theorems.hex_48.hex_12.Thm_AgnGaussTomo_adaptive_gradient_descent
import Theorems.hex_98.hex_88.Thm_AgnGaussTomo_local_refinement_geometry
import Definitions.hex_37.hex_38.Def_OptGaussTomo_boseGauss
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_4a.hex_90.Def_AgnGaussTomo_vacuum
import Definitions.hex_93.hex_6a.Def_AgnGaussTomo_Succeeds
import Theorems.hex_74.hex_40.Thm_AgnGaussTomo_bargmann_pure_realization
import Theorems.hex_b4.hex_0a.Thm_AgnGaussTomo_near_vacuum_bargmann_identification

section
namespace AgnGaussTomo
open Real

/-- Choose the step count and gradient accuracy in the adaptive refinement theorem.
The two logarithmic factors from the number of batches and the confidence allocation
are absorbed by the logarithm in Proposition 3.15. -/
theorem refinement_budget (R c : ℝ) (hR : 0 < R) (hR1 : R ≤ 1/8) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ε δ : ℝ), 1 ≤ n → 0 < ε → ε < 1 → 0 < δ → δ < 1/2 →
      ∃ (η : ℝ) (T : ℕ), 0 < η ∧ η < 1 ∧ η ≤ R/4 ∧
        3 * ((1/2:ℝ)^T * (R/4) + η)^2 ≤ ε ∧
        c * ((n:ℝ)+1)^2 / η^2 * T * log (2*((T:ℝ)+1)/δ) ≤
          C * (n:ℝ)^2 / ε * log (1/δ) * log (exp 1 + n + 1/ε + 1/δ)^C := by
  let a := R/4
  have ha : 0 < a := by dsimp [a]; positivity
  have ha8 : a ≤ 1/8 := by dsimp [a]; linarith
  let C := max 2 (120*c/a^2)
  have hC2 : 2 ≤ C := le_max_left _ _
  have hCsize : 120*c/a^2 ≤ C := le_max_right _ _
  refine ⟨C,by linarith,?_⟩
  intro n ε δ hn hε hε1 hδ hδ1
  let H := exp 1 + n + 1/ε + 1/δ
  let L := log H
  have hEL : exp 1 ≤ H := by dsimp [H]; linarith [Nat.cast_nonneg (α:=ℝ) n, one_div_pos.mpr hε,one_div_pos.mpr hδ]
  have hL : 1 ≤ L := by simpa only [L,log_exp] using log_le_log (exp_pos 1) hEL
  have hHε : 1/ε ≤ H := by dsimp [H]; linarith [Nat.cast_nonneg (α:=ℝ) n, one_div_pos.mpr hδ,exp_pos (1:ℝ)]
  have hHδ : 1/δ ≤ H := by dsimp [H]; linarith [Nat.cast_nonneg (α:=ℝ) n, one_div_pos.mpr hε,exp_pos (1:ℝ)]
  have hεL : log (1/ε) ≤ L := log_le_log (one_div_pos.mpr hε) hHε
  have hδL : log (1/δ) ≤ L := log_le_log (one_div_pos.mpr hδ) hHδ
  have hδ2 : 2 ≤ 1/δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hhalf : (1/2 : ℝ) ≤ log (1/δ) :=
    (by linarith [log_two_gt_d9] : (1/2:ℝ) ≤ log 2).trans (log_le_log (by norm_num) hδ2)
  have hlog2 : log 2 ≤ L := (log_le_log (by norm_num) hδ2).trans hδL
  have hlog : 0 ≤ log (1/ε) := log_nonneg ((le_div_iff₀ hε).mpr (by linarith))
  let T := ⌈2*log (1/ε)⌉₊
  have hT : 2*log (1/ε) ≤ (T:ℝ) := Nat.le_ceil _
  have hTL : (T:ℝ) ≤ 3*L := by
    have h := Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ)≤2) hlog)
    change (T:ℝ) < _ at h
    linarith
  have hT0 : 0 ≤ (T:ℝ) := Nat.cast_nonneg _
  have decay : (1/2:ℝ)^T ≤ ε := by
    calc (1/2:ℝ)^T = exp ((T:ℝ) * log (1/2)) := by rw [exp_nat_mul,exp_log (by norm_num)]
         _ ≤ exp (log ε) := by
           apply exp_le_exp.mpr
           rw [log_div one_ne_zero (by norm_num),log_one,zero_sub]
           rw [log_div one_ne_zero hε.ne',log_one,zero_sub] at hT
           have hz := mul_le_mul_of_nonneg_left
             (show (1/2:ℝ) ≤ log 2 by linarith [log_two_gt_d9]) hT0
           linarith
         _ = ε := exp_log hε
  let η := min a (sqrt ε/8)
  have hroot := sqrt_pos.mpr hε
  have hr2 := sq_sqrt hε.le
  have hr1 : sqrt ε ≤ 1 := (sqrt_le_one).mpr hε1.le
  have her : ε ≤ sqrt ε := by nlinarith [mul_nonneg hroot.le (sub_nonneg.mpr hr1)]
  have hη : 0 < η := lt_min ha (by positivity)
  have hηa : η ≤ a := min_le_left _ _
  have hηr : η ≤ sqrt ε/8 := min_le_right _ _
  have hlow : a*sqrt ε ≤ η := le_min (by simpa using mul_le_mul_of_nonneg_left hr1 ha.le)
    (by linarith only [mul_le_mul_of_nonneg_right ha8 hroot.le])
  refine ⟨η,T,hη,by linarith,hηa,?_,?_⟩
  · have hterm : (1/2:ℝ)^T * a ≤ sqrt ε * (1/8) :=
      mul_le_mul (decay.trans her) ha8 ha.le hroot.le
    have hs : (1/2:ℝ)^T * a + η ≤ sqrt ε/4 := by linarith
    have he := pow_le_pow_left₀ (by positivity : 0 ≤ (1/2:ℝ)^T * a + η) hs 2
    change 3 * ((1/2:ℝ)^T * a + η)^2 ≤ ε
    nlinarith
  · have hsq : a^2*ε ≤ η^2 := by
      simpa only [mul_pow,hr2] using pow_le_pow_left₀ (mul_nonneg ha.le hroot.le) hlow 2
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hdim : ((n:ℝ)+1)^2 ≤ 4*n^2 := by
      nlinarith [sq_nonneg ((n:ℝ)-1),mul_nonneg (sub_nonneg.mpr hn') (show 0 ≤ (n:ℝ)+1 by positivity)]
    have hden : c*((n:ℝ)+1)^2/η^2 ≤ c*(4*n^2)/(a^2*ε) := by
      apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hdim hc.le) (by positivity) hsq
    have hlogbatch : log (2*((T:ℝ)+1)/δ) ≤ 5*L := by
      have ht : 0 < (T:ℝ)+1 := by positivity
      rw [show 2*((T:ℝ)+1)/δ = 2*((T:ℝ)+1)*(1/δ) by ring,
        log_mul (by positivity) (one_div_pos.mpr hδ).ne',log_mul (by norm_num) ht.ne']
      linarith only [hlog2, log_le_sub_one_of_pos ht,hTL,hδL]
    have hlb : 0 ≤ log (2*((T:ℝ)+1)/δ) := log_nonneg ((le_div_iff₀ hδ).mpr (by linarith))
    have hcoef : 60*c/a^2 ≤ C*log (1/δ) := by
      calc 60*c/a^2 = (120*c/a^2)*(1/2) := by ring
           _ ≤ _ := mul_le_mul hCsize hhalf (by norm_num) (by linarith)
    have hpow : L^2 ≤ L^C := by simpa using rpow_le_rpow_of_exponent_le hL hC2
    calc
      _ ≤ c*(4*n^2)/(a^2*ε) * (3*L) * (5*L) :=
        mul_le_mul (mul_le_mul hden hTL hT0 (by positivity)) hlogbatch hlb (by positivity)
      _ = (60*c/a^2) * ((n:ℝ)^2/ε) * L^2 := by ring
      _ ≤ (C*log (1/δ)) * ((n:ℝ)^2/ε) * L^C := by gcongr
      _ = _ := by dsimp [L,H]; ring

end AgnGaussTomo
end

section
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne traceSize NuclearExpansion)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.RealRegisters (Hilbert)
open BosonicLearn BosonicResources
open scoped ENNReal

namespace AgnGaussTomo.BargmannLocalization

private lemma vac_pure (n : ℕ) : ∃ σ : State (Occupation (Fin n)),
    σ.coefficients = vacuum n ∧ σ ∈ OptGaussTomo.bosePure n := by
  classical
  obtain ⟨σ,hσ,hG⟩ := vacuum_isGaussianState n
  have he : σ.coefficients = vacuum n := funext fun i => funext fun j => hσ i j
  let v : Hilbert (Occupation (Fin n)) := lp.single 2 0 (1 : ℂ)
  refine ⟨σ,he,⟨_,_,hG⟩,v,?_,?_⟩
  · simp [v,lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  · rw [he]
    funext i j
    by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp [rankOne,vacuum,v,lp.single_apply,hi,hj]

private theorem traceDist_swap {I : Type} (X Y : Matrix I I ℂ) :
    traceDist X Y = traceDist Y X := by
  have neg_le (A : Matrix I I ℂ) : traceSize (-A) ≤ traceSize A := by
    apply le_iInf
    intro e
    let f : NuclearExpansion (-A) := {
      left := fun k => -e.left k
      right := e.right
      summable := by simpa using e.summable
      coefficients := by
        intro i j
        change -(A i j) = ∑' k, -(e.left k i) * star (e.right k j)
        simp only [e.coefficients i j, neg_mul, tsum_neg] }
    exact (iInf_le _ f).trans (le_of_eq (by simp [f]))
  have h (A B : Matrix I I ℂ) : traceDist A B ≤ traceDist B A := by
    unfold traceDist
    have hh := neg_le (B-A)
    rw [neg_sub] at hh
    gcongr
  exact le_antisymm (h X Y) (h Y X)

private theorem entry_le {I : Type} (X : Matrix I I ℂ) (i j : I) :
    ENNReal.ofReal ‖X i j‖ ≤ traceSize X := by
  apply le_iInf
  intro e
  apply ENNReal.ofReal_le_ofReal
  have h k : ‖e.left k i * star (e.right k j)‖ ≤ ‖e.left k‖ * ‖e.right k‖ := by
    rw [norm_mul, norm_star]
    exact mul_le_mul (lp.norm_apply_le_norm (by norm_num) _ _) (lp.norm_apply_le_norm (by norm_num) _ _)
      (norm_nonneg _) (norm_nonneg _)
  have hs := e.summable.of_nonneg_of_le (fun _ => norm_nonneg _) h
  rw [e.coefficients]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum h e.summable)

private lemma vacuum_infidelity {n : ℕ} (X : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ) :
    infid X (vacuum n) = 1 - (X 0 0).re := by
  classical
  unfold infid
  suffices h : (∑' i, ∑' j, X i j * vacuum n j i) = X 0 0 by rw [h]
  rw [tsum_eq_single 0]
  · rw [tsum_eq_single 0]
    · simp [vacuum]
    · intro j hj
      simp [vacuum,hj]
  · intro i hi
    simp [vacuum,hi]

/-- A Gaussian competitor whose infidelity is within `η` of the global
infimum is within `γ + √(2γ+η)` of the vacuum whenever the input is within
`γ` of it. No attainment of the infimum is needed. -/
theorem _root_.AgnGaussTomo.near_optimal_gaussian_vacuum_distance {n : ℕ}
    (ρ σ : State (Occupation (Fin n))) (hs : σ ∈ OptGaussTomo.bosePure n)
    (γ η : ℝ) (hγ : 0 ≤ γ)
    (hρ : traceDist ρ.coefficients (vacuum n) ≤ ENNReal.ofReal γ)
    (hσ : infid ρ.coefficients σ.coefficients ≤ optG ρ + η) :
    traceDist σ.coefficients (vacuum n) ≤ ENNReal.ofReal (γ + Real.sqrt (2*γ+η)) := by
  obtain ⟨v,hv,hpure⟩ := vac_pure n
  have hb : BddBelow (Set.range (fun τ : OptGaussTomo.bosePure n =>
      infid ρ.coefficients τ.val.coefficients)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨τ,rfl⟩
    exact (pure_reference_infidelity_estimates ρ τ.val τ.property.2).1
  have hopt : optG ρ ≤ infid ρ.coefficients v.coefficients :=
    ciInf_le hb (⟨v,hpure⟩ : OptGaussTomo.bosePure n)
  rw [hv,vacuum_infidelity] at hopt
  have hz := entry_le (ρ.coefficients - vacuum n) 0 0
  have hN := (ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))).mp hρ
  rw [mul_two,← ENNReal.ofReal_add hγ hγ] at hN
  have hd := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hγ hγ)).mp (hz.trans hN)
  change ‖ρ.coefficients 0 0 - (if (0 : Occupation (Fin n))=0 ∧ (0 : Occupation (Fin n))=0
    then 1 else 0)‖ ≤ γ + γ at hd
  simp only [and_self, if_true] at hd
  have hr := (neg_le_abs ((ρ.coefficients 0 0-1).re)).trans (Complex.abs_re_le_norm _)
  simp only [Complex.sub_re,Complex.one_re] at hr
  have hgap : infid ρ.coefficients σ.coefficients ≤ 2*γ+η := by linarith only [hd,hr,hopt,hσ]
  obtain ⟨w,hw,he⟩ := hs.2
  have htr := trace_dist_pure_reference ρ w hw
  rw [← he] at htr
  calc traceDist σ.coefficients (vacuum n) ≤ traceDist σ.coefficients ρ.coefficients +
        traceDist ρ.coefficients (vacuum n) := traceDist_triangle _ _ _
       _ ≤ ENNReal.ofReal (Real.sqrt (2*γ+η)) + ENNReal.ofReal γ := by
         rw [traceDist_swap σ.coefficients ρ.coefficients]
         exact add_le_add (htr.trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hgap))) hρ
       _ = _ := by rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) hγ, add_comm]

/-- A large vacuum coefficient forces every normalizable Bargmann representation
into a small parameter ball. The constants are independent of the number of modes. -/
theorem _root_.AgnGaussTomo.bargmann_parameters_of_vacuum_overlap :
    ∃ ξ C : ℝ, 0 < ξ ∧ 0 < C ∧ ∀ (n : ℕ) (θ : Pspace n)
      (σ : State (Occupation (Fin n))), σ.coefficients = rankOne (psi θ) →
      opNorm θ.A < 1 → Real.sqrt (1 - ‖psi θ 0‖^2) ≤ ξ →
      ‖θ‖ ≤ C * Real.sqrt (1 - ‖psi θ 0‖^2) := by
  obtain ⟨ξ,hξ,C,hC,hchart⟩ := lemma_2_7
  refine ⟨ξ,C,hξ,hC,?_⟩
  intro n θ σ he hA hc
  obtain ⟨v,hv,hpure⟩ := vac_pure n
  obtain ⟨w,hw,hew⟩ := hpure.2
  have ht := trace_dist_pure_reference σ w hw
  have hbase : rankOne w = vacuum n := hew.symm.trans hv
  rw [hbase] at ht
  change traceDist σ.coefficients (vacuum n) ≤ ENNReal.ofReal (Real.sqrt (infid σ.coefficients (vacuum n))) at ht
  rw [vacuum_infidelity, he] at ht
  have hf : ((rankOne (psi θ)) 0 0).re = ‖psi θ 0‖^2 := by
    simp [rankOne,Complex.mul_conj,Complex.sq_norm]
  rw [hf] at ht
  have h := (hchart n θ hA (ht.trans (ENNReal.ofReal_le_ofReal hc))).trans
    (mul_le_mul_right ht _)
  rw [← ENNReal.ofReal_mul hC.le] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (Real.sqrt_nonneg _))).mp h

/-- Every prescribed Bargmann parameter ball contains all charted pure Gaussian
competitors sufficiently close to optimality for inputs sufficiently close to
vacuum. The input radius and near-optimality tolerance are dimension-free. -/
theorem _root_.AgnGaussTomo.near_optimal_bargmann_localization (R : ℝ) (hR : 0 < R) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (n : ℕ) (ρ σ : State (Occupation (Fin n))) (θ : Pspace n),
      traceDist ρ.coefficients (vacuum n) ≤ ENNReal.ofReal γ →
      σ ∈ OptGaussTomo.bosePure n → σ.coefficients = rankOne (psi θ) →
      opNorm θ.A < 1 → infid ρ.coefficients σ.coefficients ≤ optG ρ + γ → ‖θ‖ < R := by
  obtain ⟨ξ,hξ,C,hC,hchart⟩ := lemma_2_7
  let a := min 1 (min ξ (R/C))
  have ha : 0 < a := lt_min zero_lt_one (lt_min hξ (div_pos hR hC))
  have ha1 : a ≤ 1 := min_le_left _ _
  have haξ : a ≤ ξ := (min_le_right _ _).trans (min_le_left _ _)
  have haR : a ≤ R/C := (min_le_right _ _).trans (min_le_right _ _)
  let γ := a^2/16
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hroot : Real.sqrt (2*γ+γ) ≤ a/2 := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    dsimp [γ]
    nlinarith only [sq_nonneg a]
  have hdist : γ + Real.sqrt (2*γ+γ) < a := by
    dsimp [γ] at hroot ⊢
    nlinarith only [hroot,ha,mul_nonneg ha.le (sub_nonneg.mpr ha1)]
  refine ⟨γ,hγ,?_⟩
  intro n ρ σ θ hρ hs he hA hσ
  have hd := near_optimal_gaussian_vacuum_distance ρ σ hs γ γ hγ.le hρ hσ
  rw [he] at hd
  have hp := (hchart n θ hA (hd.trans (ENNReal.ofReal_le_ofReal (hdist.le.trans haξ)))).trans
    (mul_le_mul_right hd _)
  rw [← ENNReal.ofReal_mul hC.le] at hp
  have hb := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (by positivity))).mp hp
  exact hb.trans_lt ((mul_lt_mul_of_pos_left hdist hC).trans_le
    (by simpa [mul_comm] using (le_div_iff₀ hC).mp haR))

/-- Local surjectivity of the Bargmann chart near the vacuum suffices to
approximate the global Gaussian infimum in any prescribed parameter ball. -/
theorem _root_.AgnGaussTomo.local_bargmann_approximates_optG
    (reverse : ∃ ξ : ℝ, 0 < ξ ∧ ∀ (n : ℕ) (σ : State (Occupation (Fin n))),
      σ ∈ OptGaussTomo.bosePure n → traceDist σ.coefficients (vacuum n) ≤ ENNReal.ofReal ξ →
      ∃ θ : Pspace n, opNorm θ.A < 1 ∧ σ.coefficients = rankOne (psi θ))
    (R : ℝ) (hR : 0 < R) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (n : ℕ) (ρ : State (Occupation (Fin n))),
      traceDist ρ.coefficients (vacuum n) ≤ ENNReal.ofReal γ →
      ∀ τ : ℝ, 0 < τ → ∃ θ : Pspace n, ‖θ‖ ≤ R ∧ fobj ρ.coefficients θ ≤ optG ρ + τ := by
  obtain ⟨ξ,hξ,chart⟩ := reverse
  obtain ⟨g,hg,localized⟩ := near_optimal_bargmann_localization R hR
  let a := min 1 ξ
  let γ := min g (a^2/16)
  have ha : 0 < a := lt_min zero_lt_one hξ
  have ha1 : a ≤ 1 := min_le_left _ _
  have hγ : 0 < γ := lt_min hg (by positivity)
  have hγg : γ ≤ g := min_le_left _ _
  have hγa : γ ≤ a^2/16 := min_le_right _ _
  have hroot : Real.sqrt (2*γ+γ) ≤ a/2 := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith only [hγa,sq_nonneg a]
  have hd : γ + Real.sqrt (2*γ+γ) ≤ ξ := by
    refine le_trans ?_ (min_le_right 1 ξ)
    change γ + Real.sqrt (2*γ+γ) ≤ a
    nlinarith only [hγa,hroot,ha,mul_nonneg ha.le (sub_nonneg.mpr ha1)]
  refine ⟨γ,hγ,?_⟩
  intro n ρ hρ τ hτ
  obtain ⟨v,_,hv⟩ := vac_pure n
  let : Nonempty ↥(OptGaussTomo.bosePure n) := ⟨⟨v,hv⟩⟩
  have hlt : optG ρ < optG ρ + min τ γ := lt_add_of_pos_right _ (lt_min hτ hγ)
  obtain ⟨σ,hσ⟩ := exists_lt_of_ciInf_lt hlt
  have hγσ : infid ρ.coefficients σ.val.coefficients ≤ optG ρ + γ :=
    hσ.le.trans (add_le_add (le_refl _) (min_le_right _ _))
  have near := near_optimal_gaussian_vacuum_distance ρ σ.val σ.property γ γ hγ.le hρ hγσ
  obtain ⟨θ,hA,he⟩ := chart n σ.val σ.property (near.trans (ENNReal.ofReal_le_ofReal hd))
  refine ⟨θ,(localized n ρ σ.val θ (hρ.trans (ENNReal.ofReal_le_ofReal hγg))
    σ.property he hA (hγσ.trans (add_le_add (le_refl _) hγg))).le,?_⟩
  have heq : fobj ρ.coefficients θ = infid ρ.coefficients σ.val.coefficients := by
    rw [he]
    simp only [fobj,infid,rankOne,mul_comm,mul_assoc]
  exact heq.le.trans (hσ.le.trans (add_le_add (le_refl _) (min_le_left _ _)))

end AgnGaussTomo.BargmannLocalization
end

section
open MeasureTheory ProbabilityTheory BosonicLearn
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal
namespace AgnGaussTomo.LocalRefinement
noncomputable section

private lemma zero_mode_eq (σ τ : State (Occupation (Fin 0))) :
    σ.coefficients = τ.coefficients := by
  have huniq : ∀ u v : Occupation (Fin 0), u = v := fun u v => funext fun i => i.elim0
  have hval : ∀ (τ : State (Occupation (Fin 0))) (u v : Occupation (Fin 0)),
      τ.coefficients u v = 1 := by
    intro τ u v
    have hd := τ.density
    rw [huniq v u]
    have him : (τ.coefficients u u).im = 0 := by
      classical
      have h := (hd.2.1 {u} (fun _ => 1)).1
      simpa using h
    have hre : (τ.coefficients u u).re = 1 := by
      have h := hd.2.2.2
      rw [tsum_eq_single u (fun i hi => absurd (huniq i u) hi)] at h
      exact h
    exact Complex.ext (by simp [hre]) (by simp [him])
  ext i j
  rw [hval σ i j,hval τ i j]

private def emptyScheme : AdaptiveScheme 0 0 Unit where
  povm i := i.elim0
  round _ i := i.elim0
  round_markov _ i := i.elim0
  round_born _ _ i := i.elim0

private lemma objective_agrees {n : ℕ} (ρ : State (Occupation (Fin n))) (x : Pspace n) :
    infid ρ.coefficients (rankOne (psi x)) = fobj ρ.coefficients x := by
  unfold infid fobj rankOne
  congr 2
  apply tsum_congr
  intro i
  apply tsum_congr
  intro j
  ring

/-- The uniform fixed-chart experiment can be used with every input once the
pure Gaussian competitors near the optimum have been localized in the chart. -/
theorem local_refinement_of_chart
    (forward : ∀ {n : ℕ} (θ : Pspace n), ‖θ‖ ≤ 1/8 → ∃ σ : State (Occupation (Fin n)),
      σ.coefficients = rankOne (psi θ) ∧ σ ∈ OptGaussTomo.bosePure n)
    (localize : ∀ R : ℝ, 0 < R → ∃ γ : ℝ, 0 < γ ∧
      ∀ (n : ℕ) (ρ : State (Occupation (Fin n))),
        traceDist ρ.coefficients (vacuum n) ≤ ENNReal.ofReal γ →
        ∀ τ : ℝ, 0 < τ → ∃ θ : Pspace n, ‖θ‖ ≤ R ∧ fobj ρ.coefficients θ ≤ optG ρ + τ) : ∃ γ₁ : ℝ, 0 < γ₁ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (ε δ : ℝ), 0 < ε → ε < 1 → 0 < δ → δ < 1 / 2 →
      ∃ (N : ℕ) (O : Type) (_ : MeasurableSpace O) (S : BosonicLearn.AdaptiveScheme n N O)
        (est : (Fin N → O) → State (Occupation (Fin n))),
        (N : ℝ) ≤ C * (n : ℝ) ^ 2 / ε * Real.log (1 / δ) *
          Real.log (Real.exp 1 + n + 1 / ε + 1 / δ) ^ C ∧
        (∀ x, est x ∈ OptGaussTomo.bosePure n) ∧
        ∀ ρ : State (Occupation (Fin n)),
          BosonicLearn.traceDist ρ.coefficients (vacuum n) ≤ ENNReal.ofReal γ₁ →
          Succeeds S ρ.coefficients
            (fun x => infid ρ.coefficients (est x).coefficients ≤ optG ρ + ε) δ := by
  classical
  obtain ⟨R,γ,hR,hR16,hγ,geometry⟩ := local_refinement_geometry
  obtain ⟨γ',hγ',loc⟩ := localize R hR
  obtain ⟨c,hc,alg⟩ := adaptive_gradient_descent
  have hR8 : R ≤ 1/8 := by linarith
  obtain ⟨C,hC,budget⟩ := refinement_budget R c hR hR8 hc
  refine ⟨min γ γ',lt_min hγ hγ',C,hC,?_⟩
  intro n ε δ hε hε1 hδ hδ1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨σ,_,hσ⟩ := forward (n:=0) 0 (by norm_num)
    refine ⟨0,Unit,inferInstance,emptyScheme,fun _ => σ,by simp,fun _ => hσ,?_⟩
    intro ρ _
    let : Nonempty (OptGaussTomo.bosePure 0) := ⟨⟨σ,hσ⟩⟩
    have h : infid ρ.coefficients σ.coefficients ≤ optG ρ := by
      apply le_ciInf
      intro u
      rw [zero_mode_eq σ u.val]
    refine ⟨Set.univ,MeasurableSet.univ,fun _ _ => by linarith only [h,hε],?_⟩
    simpa [transcriptLaw,sequentialLaw] using (ENNReal.ofReal_le_one.mpr (show 1-δ ≤ 1 by linarith))
  obtain ⟨η,T,hη,hη1,hηR,hacc,hcopy⟩ := budget n ε δ hn hε hε1 hδ hδ1
  obtain ⟨N,a,b,S,estimate,hN,_,hg⟩ := alg n T η δ hη hη1 hδ hδ1
  let safe (x : Pspace n) : Pspace n := if ‖x‖ ≤ 1/8 then x else 0
  have hsafe (x : Pspace n) : ‖safe x‖ ≤ 1/8 := by
    dsimp only [safe]
    split_ifs with hx
    · exact hx
    · norm_num
  choose state coeff pure using fun x : Pspace n => forward (safe x) (hsafe x)
  refine ⟨N,Fin a × Fin b,inferInstance,S,fun x => state (estimate x),hN.trans hcopy,fun _ => pure _,?_⟩
  intro ρ hρ
  obtain ⟨hf,hdg,hH,θ,hθ,hstat,hm⟩ := geometry n ρ (hρ.trans (ENNReal.ofReal_le_ofReal (min_le_left ..)))
  have near := loc n ρ (hρ.trans (ENNReal.ofReal_le_ofReal (min_le_right ..)))
  have hopt : fobj ρ.coefficients θ ≤ optG ρ := by
    by_contra! h
    obtain ⟨z,hz,loss⟩ := near ((fobj ρ.coefficients θ-optG ρ)/2) (by linarith only [h])
    have zz : fobj ρ.coefficients θ ≤ fobj ρ.coefficients z := hm (a:=z) (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)
    linarith only [zz,loss,h]
  obtain ⟨E,me,good,mass⟩ := hg ρ R θ hR hR8 hηR hθ hstat hf hdg hH
  refine ⟨E,me,?_ ,mass⟩
  intro x hx
  obtain ⟨hxR,hobj⟩ := good x hx
  have hz : safe (estimate x) = estimate x := if_pos (by linarith only [hxR,hR16])
  rw [coeff,objective_agrees,hz]
  have hstep : 3*((1/2:ℝ)^T*‖θ‖+η)^2 ≤ 3*((1/2:ℝ)^T*(R/4)+η)^2 := by gcongr
  linarith only [hobj,hstep,hacc,hopt]

end
end AgnGaussTomo.LocalRefinement
end

open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open AgnGaussTomo

theorem solution : ∃ γ₁ : ℝ, 0 < γ₁ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (ε δ : ℝ), 0 < ε → ε < 1 → 0 < δ → δ < 1 / 2 →
      ∃ (N : ℕ) (O : Type) (_ : MeasurableSpace O) (S : BosonicLearn.AdaptiveScheme n N O)
        (est : (Fin N → O) → State (Occupation (Fin n))),
        (N : ℝ) ≤ C * (n : ℝ) ^ 2 / ε * Real.log (1 / δ) *
          Real.log (Real.exp 1 + n + 1 / ε + 1 / δ) ^ C ∧
        (∀ x, est x ∈ OptGaussTomo.bosePure n) ∧
        ∀ ρ : State (Occupation (Fin n)),
          BosonicLearn.traceDist ρ.coefficients (vacuum n) ≤ ENNReal.ofReal γ₁ →
          Succeeds S ρ.coefficients
            (fun x => infid ρ.coefficients (est x).coefficients ≤ optG ρ + ε) δ :=
  LocalRefinement.local_refinement_of_chart bargmann_pure_realization
    (local_bargmann_approximates_optG near_vacuum_bargmann_identification)
