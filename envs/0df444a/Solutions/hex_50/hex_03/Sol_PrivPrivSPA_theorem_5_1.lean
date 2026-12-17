-- Prove2me | solution 1 for PrivPrivSPA.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:06:53.773298+00:00
-- url     : https://prove2.me/submissions/ed92b420-4c09-44d6-8595-6c12a87bf5b5

import Theorems.hex_b2.hex_4b.Thm_PrivPrivSPA_priority_frontier_implementation
import Theorems.hex_2b.hex_f3.Thm_PrivPrivSPA_frontier_value_decomposition
import Theorems.hex_3e.hex_fa.Thm_PrivPrivSPA_calibrate_frontier_price
import Theorems.hex_c1.hex_14.Thm_PrivPrivSPA_frontier_branch_weights
import Theorems.hex_a0.hex_95.Thm_PrivPrivSPA_common_value_split
import Theorems.hex_95.hex_b8.Thm_PrivPrivSPA_theorem_3_1
import Theorems.hex_e1.hex_84.Thm_PrivPrivSPA_surplus_add_revenue
open PrivPrivSPA MeasureTheory ProbabilityTheory
open scoped ENNReal
theorem solution {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (hP : P.CommonOrSinglePositive)
    (ε : ℝ) (hε : 0 < ε) (B R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R) (hsum : B + R = P.welMax)
    (hBle : B ≤ P.welMax - ε)
    (hfix : 0 < B ∨ P.MaxNondegenerate ∨ ∀ v ∈ P.pmf.support, ∀ i j, v i = v j) :
    ∃ (S : Fin N → Type) (_ : ∀ i, MeasurableSpace (S i)) (I : InfoStructure P S)
      (σ : (i : Fin N) → MixedStrategy (S i)),
      I.IsPrivatePrivate ∧ I.IsBNE σ ∧ I.IsEfficient σ ∧ I.revenue σ = R ∧
        I.surplus σ = B := by
  classical
  by_cases hC : ∀ v ∈ P.pmf.support, ∀ i j, v i = v j
  · obtain ⟨I,hPP,hσ,he,hr,hs⟩ := common_value_split hN P hC R hR (by linarith)
    exact ⟨_,_,I,_,hPP,hσ,he,hr,by linarith⟩
  by_cases hB' : 0 < B
  swap
  · have hzero : B=0 := le_antisymm (le_of_not_gt hB') hB
    have hnon := (hfix.resolve_left hB').resolve_right hC
    obtain ⟨S,ms,I,σ,hPP,hσ,he,hr⟩ := theorem_3_1 hN P hnon
    have H := surplus_add_revenue hN P S I σ (fun i => (hσ.1 i).1)
    rw [hr,show I.welfare σ = P.welMax from he] at H
    exact ⟨S,ms,I,σ,hPP,hσ,he,hr.trans (by linarith),by linarith⟩
  obtain ⟨q,c,d,C,D,hCP,hDP,hq,hq1,hc,hcv,hd,hdv,hm,hmix,hCA,hCE,hDA,hDE⟩ := frontier_value_decomposition hN P hP hC
  let k : Fin N := ⟨0,by omega⟩
  let : Nonempty (Fin N) := ⟨k⟩
  have hRpos : 0 < R := by linarith
  have hRm : R < P.welMax := by linarith
  obtain ⟨p,hp,hpq,hp1,hpc,hL,hH⟩ := frontier_branch_weights q c ((1-q)*d) R hq hq1 hc
    (mul_pos (sub_pos.mpr hq1) hd) hRpos (hm ▸ hRm)
  let t := (q-p)/(1-p)
  let u := (1-q)/(1-p)
  have hden : 0 < 1-p := sub_pos.mpr hp1
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hpq) hden.le
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hq1.le) hden.le
  have htu : t+u=1 := by dsimp [t,u]; field_simp; ring
  have ht' : (1-p)*t=q-p := mul_div_cancel₀ _ hden.ne'
  have hu' : (1-p)*u=1-q := mul_div_cancel₀ _ hden.ne'
  let Ctop := if p=0 then P.vbar else c
  have hRV : R < P.vbar := hRm.trans_le (by rw [hm]; nlinarith only [mul_nonneg hq (sub_nonneg.mpr hcv),mul_nonneg (sub_nonneg.mpr hq1.le) (sub_nonneg.mpr hdv)])
  have htR : R < Ctop := by by_cases h : p=0 <;> simp [Ctop,h, hRV,hpc.resolve_left]
  have htop : Ctop ≤ P.vbar := by dsimp [Ctop]; split <;> linarith
  have hlo : t*c < R := by dsimp [t]; rw [div_mul_eq_mul_div,div_lt_iff₀ hden]; linarith only [hL]
  have hhi : R < t*c+u*d := by dsimp [t,u]; rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,lt_div_iff₀ hden]; linarith only [hH]
  obtain ⟨a,b,hla,hab,hbh,hr⟩ := calibrate_frontier_price hN k (t*c) R (min (t*c+u*d) Ctop) p hlo (lt_min hhi htR) hp hp1.le
  let W (i : Fin N) := ENNReal.ofReal t • C + ENNReal.ofReal u • D i
  have hW (i : Fin N) : IsProbabilityMeasure (W i) := by
    constructor
    simp [W,Measure.smul_apply,← ENNReal.ofReal_add ht hu,htu]
  have heqw (i : Fin N) : tieWeightedLaw P i = ENNReal.ofReal p • C + ENNReal.ofReal (1-p) • W i := by
    rw [hmix]
    simp only [W,smul_add,smul_smul,← ENNReal.ofReal_mul hden.le,ht',hu',← add_assoc,← add_smul,← ENNReal.ofReal_add hp (sub_nonneg.mpr hpq)]
    ring_nf
  let α := (N:ℝ≥0∞)⁻¹
  have hprior : P.law = ENNReal.ofReal p • C + ENNReal.ofReal (1-p) • (α • ∑ i, W i) := by
    rw [← average_tieWeightedLaw hN P]
    simp only [heqw,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Finset.smul_sum,smul_add]
    rw [← Nat.cast_smul_eq_nsmul (R := ℝ≥0∞),smul_smul,ENNReal.inv_mul_cancel (by exact_mod_cast (show N ≠ 0 by omega)) (by simp),one_smul]
    exact congrArg (_ + ·) (smul_comm _ _ _)
  have hDb (i j) : ∀ᵐ v ∂D i, v j ∈ Set.Icc 0 P.vbar := by
    filter_upwards [hDA i] with v hv
    by_cases h : j=i
    · exact h ▸ ⟨hv.1.1.le,hv.1.2⟩
    · rw [hv.2 j h]; exact ⟨le_rfl,(P.V_subset P.vbar_isGreatest.1).1⟩
  have hWW (i) : ∀ᵐ v ∂W i, v i = maxv v ∧ ∀ j, v j ∈ Set.Icc 0 P.vbar := by
    rw [show W i = _ + _ from rfl,ae_add_measure_iff]
    constructor
    · apply Measure.ae_smul_measure
      filter_upwards [hCA] with v hv
      obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := v)
      exact ⟨(hv.1 i j).trans hj,hv.2⟩
    · apply Measure.ae_smul_measure
      filter_upwards [hDA i,ae_all_iff.mpr (hDb i)] with v hv hb
      refine ⟨le_antisymm (le_ciSup (Finite.bddAbove_range v) i) (ciSup_le fun j => ?_),hb⟩
      by_cases h : j=i
      · simp [h]
      · rw [hv.2 j h]; exact hv.1.1.le
  have hcalc (i j) : ∫ v, v j ∂W i = t*c + u*(∫ v, v j ∂D i) := by
    have hi {M : Measure (Fin N → ℝ)} [IsFiniteMeasure M] (h : ∀ᵐ v ∂M, v j ∈ Set.Icc 0 P.vbar) :
        Integrable (fun v => v j) M := (integrable_const P.vbar).mono' (measurable_pi_apply j).aestronglyMeasurable
          (h.mono fun _ H => (Real.norm_of_nonneg H.1).trans_le H.2)
    rw [show W i = _ + _ from rfl,integral_add_measure ((hi (hCA.mono fun _ h => h.2 j)).smul_measure ENNReal.ofReal_ne_top)
      ((hi (hDb i j)).smul_measure ENNReal.ofReal_ne_top)]
    simp [integral_smul_measure,hCE,ENNReal.toReal_ofReal ht,ENNReal.toReal_ofReal hu]
  obtain ⟨I,hPP,hσ,he,hrv⟩ := priority_frontier_implementation hN P k a b Ctop p ((mul_nonneg ht hc).trans hla.le) hab
    (hbh.trans_le (min_le_right _ _)) htop hp hp1 C W hprior hCA
    (fun hp' j => by simpa [Ctop,hp'.ne'] using hCE j) hWW
    (fun i => by rw [hcalc,hDE]; exact hbh.le.trans (min_le_left _ _))
    (fun i j hj => by rw [hcalc,integral_eq_zero_of_ae ((hDA i).mono fun _ h => h.2 j hj),mul_zero,add_zero]; exact hla.le)
  have hrev := hrv.trans hr
  have acc := surplus_add_revenue hN P _ I _ (fun i => (hσ.1 i).1)
  rw [hrev,show I.welfare _ = P.welMax from he] at acc
  exact ⟨_,_,I,_,hPP,hσ,he,hrev,by linarith⟩
