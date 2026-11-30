-- Prove2me | solution 1 for CoVaRMC.Batching.Supplement.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:30:17.356044+00:00
-- url     : https://prove2.me/submissions/03b12b25-7c89-454b-8f08-016ac5701d17

import Mathlib
import Definitions.hex_16.hex_8c.Def_CoVaRMC_Batching_Setting
import Definitions.hex_36.hex_0a.Def_CoVaRMC_Batching_Supplement_Model

open MeasureTheory ProbabilityTheory Filter Topology

open CoVaRMC
open CoVaRMC.Batching
open CoVaRMC.Batching.Supplement

/-- Lemma 7, p. 20 (corrected: the never-satisfied moment hypothesis is dropped): under Assumptions 1
and 2, `(1/n₂) ∑_{k=1}^{n₂} Q_k(y, ṽ_α) - E[Q(y, ṽ_α) | ṽ_α] → 0` and
`(1/n₂) ∑_{k=1}^{n₂} Q_k(ṽ_α) - E[Q(ṽ_α) | ṽ_α] → 0` in probability as `n₂ → ∞`, uniformly in
`n₁ ≥ 1` (along every `n₁(ν) ≥ 1` and `n₂(ν) → ∞`). -/
theorem solution {d' : ℕ} (M : DeltaGamma d') (hγ : 0 < M.γ1d)
    (D : JointDensity) (Fc : ℝ → ℝ → ℝ) (α β : ℝ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (v c : ℝ) (𝒳 𝒴 : Set ℝ) (hFc : IsCondCDFVersion D Fc) (hA1 : Assumption1 D Fc v c 𝒳 𝒴)
    (hv : D.FX v = α) (hc : Fc c v = β) (hlaw : lawXY M = D.law) (hA2 : Assumption2 M 𝒴)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z1 : ℕ → Ω → (Fin d' → ℝ) × ℝ) (W2 : ℕ → Ω → Fin d' → ℝ) (hS : IsTwoStageSample P Z1 W2)
    (n1 n2 : ℕ → ℕ) (hn1 : ∀ ν, 0 < n1 ν) (hn2 : Tendsto n2 atTop atTop) (y : ℝ) :
    TendstoInMeasure P
      (fun ν ω => (n2 ν : ℝ)⁻¹ * ∑ k ∈ Finset.range (n2 ν), M.Qy y (vTilde M Z1 α (n1 ν) ω) (W2 k ω)
        - EQy M y (vTilde M Z1 α (n1 ν) ω)) atTop (fun _ => 0) ∧
    TendstoInMeasure P
      (fun ν ω => (n2 ν : ℝ)⁻¹ * ∑ k ∈ Finset.range (n2 ν), M.Qx (vTilde M Z1 α (n1 ν) ω) (W2 k ω)
        - EQ M (vTilde M Z1 α (n1 ν) ω)) atTop (fun _ => 0) := by
          classical
          obtain ⟨hA2Qx, -, hEQd, -, -⟩ := hA2
          haveI hstdW : IsProbabilityMeasure (stdW d') := by unfold stdW; infer_instance
          -- B1: basic facts
          have hq1 : ∀ w x, 0 ≤ M.q1 w x := by
            intro w x
            unfold DeltaGamma.q1 DeltaGamma.lam
            split_ifs
            · exact div_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.sqrt_nonneg _)
            · exact le_rfl
          have hq2 : ∀ w x, 0 ≤ M.q2 w x := by
            intro w x
            unfold DeltaGamma.q2 DeltaGamma.lam
            split_ifs
            · exact div_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.sqrt_nonneg _)
            · exact le_rfl
          have hQy0 : ∀ x w, 0 ≤ M.Qy y x w := by
            intro x w
            unfold DeltaGamma.Qy
            refine add_nonneg ?_ ?_
            · split_ifs
              · exact hq1 w x
              · exact le_rfl
            · split_ifs
              · exact hq2 w x
              · exact le_rfl
          have hQyle : ∀ x w, M.Qy y x w ≤ M.Qx x w := by
            intro x w
            unfold DeltaGamma.Qy DeltaGamma.Qx
            refine add_le_add ?_ ?_
            · split_ifs
              · exact le_rfl
              · exact hq1 w x
            · split_ifs
              · exact le_rfl
              · exact hq2 w x
          have hcxi : Continuous (fun p : ℝ × (Fin d' → ℝ) => M.xi1 p.2) := by
            unfold DeltaGamma.xi1; fun_prop
          have hceta : Continuous (fun p : ℝ × (Fin d' → ℝ) => M.eta p.2) := by
            unfold DeltaGamma.eta; fun_prop
          have hclam : Continuous (fun p : ℝ × (Fin d' → ℝ) => M.lam p.2 p.1) := by
            unfold DeltaGamma.lam; fun_prop
          have hcr1 : Continuous (fun p : ℝ × (Fin d' → ℝ) => M.r1 p.2 p.1) := by
            unfold DeltaGamma.r1; fun_prop
          have hcr2 : Continuous (fun p : ℝ × (Fin d' → ℝ) => M.r2 p.2 p.1) := by
            unfold DeltaGamma.r2; fun_prop
          have hmg : MeasurableSet {p : ℝ × (Fin d' → ℝ) | M.gStar p.2 < p.1} := by
            unfold DeltaGamma.gStar
            exact measurableSet_lt (hcxi.measurable.sub measurable_const) measurable_fst
          have hmq1 : Measurable (fun p : ℝ × (Fin d' → ℝ) => M.q1 p.2 p.1) := by
            unfold DeltaGamma.q1
            exact Measurable.ite hmg
              (((measurable_gaussianPDFReal 0 1).comp hcr1.measurable).div hclam.measurable)
              measurable_const
          have hmq2 : Measurable (fun p : ℝ × (Fin d' → ℝ) => M.q2 p.2 p.1) := by
            unfold DeltaGamma.q2
            exact Measurable.ite hmg
              (((measurable_gaussianPDFReal 0 1).comp hcr2.measurable).div hclam.measurable)
              measurable_const
          have hQxm : Measurable (fun p : ℝ × (Fin d' → ℝ) => M.Qx p.1 p.2) := by
            unfold DeltaGamma.Qx
            exact hmq1.add hmq2
          have hQym : Measurable (fun p : ℝ × (Fin d' → ℝ) => M.Qy y p.1 p.2) := by
            unfold DeltaGamma.Qy
            refine Measurable.add (Measurable.ite ?_ hmq1 measurable_const)
              (Measurable.ite ?_ hmq2 measurable_const)
            · unfold DeltaGamma.Y1
              exact measurableSet_le ((hceta.add (continuous_const.mul hcr1)).add
                (continuous_const.mul (hcr1.pow 2))).measurable measurable_const
            · unfold DeltaGamma.Y2
              exact measurableSet_le ((hceta.add (continuous_const.mul hcr2)).add
                (continuous_const.mul (hcr2.pow 2))).measurable measurable_const
          have hQx0 : ∀ x w, 0 ≤ M.Qx x w := fun x w => add_nonneg (hq1 w x) (hq2 w x)
          -- B2a: level sets of gStar are null (from continuity of EQ)
          have hlevel : ∀ x0 : ℝ, stdW d' {w | M.gStar w = x0} = 0 := by
            clear * - hγ hq2 hQx0 hA2Qx hEQd hstdW
            intro x0
            by_contra hp
            have hgm : Measurable M.gStar := by
              unfold DeltaGamma.gStar DeltaGamma.xi1; fun_prop
            have hSm : MeasurableSet {w | M.gStar w = x0} := measurableSet_eq_fun hgm measurable_const
            obtain ⟨p, hpdef⟩ : ∃ p, p = (stdW d').real {w | M.gStar w = x0} := ⟨_, rfl⟩
            have hp0 : 0 < p := by
              rw [hpdef, measureReal_def]; exact ENNReal.toReal_pos hp (measure_ne_top _ _)
            obtain ⟨L, hL⟩ : ∃ L, L = √(4 * M.γ1d) := ⟨_, rfl⟩
            obtain ⟨B, hB⟩ : ∃ B, B = (|M.δ1d| + L) / (2 * M.γ1d) := ⟨_, rfl⟩
            have hφB : 0 < gaussianPDFReal 0 1 B := gaussianPDFReal_pos _ _ _ one_ne_zero
            obtain ⟨c, hc⟩ : ∃ c, c = p * gaussianPDFReal 0 1 B := ⟨_, rfl⟩
            have hc0 : 0 < c := by rw [hc]; exact mul_pos hp0 hφB
            have hlow : ∀ x, x0 < x → x ≤ x0 + 1 → c / √(4 * M.γ1d * (x - x0)) ≤ EQ M x := by
              intro x hx1 hx2
              have hpos : 0 < 4 * M.γ1d * (x - x0) := mul_pos (by linarith only [hγ]) (by linarith only [hx1])
              have hlpos : 0 < √(4 * M.γ1d * (x - x0)) := Real.sqrt_pos.mpr hpos
              have hpt : ∀ w ∈ {w | M.gStar w = x0},
                  gaussianPDFReal 0 1 B / √(4 * M.γ1d * (x - x0)) ≤ M.Qx x w := by
                intro w hw
                simp only [Set.mem_ofPred_eq] at hw
                have hxi : M.xi1 w = x0 + M.δ1d ^ 2 / (4 * M.γ1d) := by
                  rw [← hw]; unfold DeltaGamma.gStar; ring
                have hlam : M.lam w x = √(4 * M.γ1d * (x - x0)) := by
                  unfold DeltaGamma.lam; rw [hxi]; congr 1; field_simp; ring
                have hq1 : M.q1 w x = gaussianPDFReal 0 1 (M.r1 w x) / √(4 * M.γ1d * (x - x0)) := by
                  unfold DeltaGamma.q1; rw [if_pos (by rw [hw]; exact hx1), hlam]
                have hlamL : √(4 * M.γ1d * (x - x0)) ≤ L := by
                  rw [hL]; apply Real.sqrt_le_sqrt
                  have := mul_le_mul_of_nonneg_left (show x - x0 ≤ 1 by linarith only [hx2])
                    (show (0:ℝ) ≤ 4 * M.γ1d by linarith only [hγ])
                  linarith only [this]
                have hr1 : |M.r1 w x| ≤ B := by
                  unfold DeltaGamma.r1; rw [hlam, hB, abs_div, abs_of_pos (by linarith only [hγ] : (0:ℝ) < 2 * M.γ1d)]
                  apply div_le_div_of_nonneg_right _ (by linarith only [hγ])
                  have h1 := abs_add_le (-M.δ1d) (-√(4 * M.γ1d * (x - x0)))
                  rw [abs_neg, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
                  rw [show -M.δ1d - √(4 * M.γ1d * (x - x0)) = -M.δ1d + -√(4 * M.γ1d * (x - x0)) by ring]
                  linarith only [h1, hlamL]
                have hφ : gaussianPDFReal 0 1 B ≤ gaussianPDFReal 0 1 (M.r1 w x) := by
                  simp only [gaussianPDFReal]
                  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
                  apply Real.exp_le_exp.mpr
                  have hsq : (M.r1 w x - 0) ^ 2 ≤ (B - 0) ^ 2 := by
                    rw [sub_zero, sub_zero, ← sq_abs (M.r1 w x)]
                    exact pow_le_pow_left₀ (abs_nonneg _) hr1 2
                  apply div_le_div_of_nonneg_right _ (by norm_num)
                  linarith only [hsq]
                unfold DeltaGamma.Qx
                rw [hq1]
                have := div_le_div_of_nonneg_right hφ hlpos.le
                linarith only [this, hq2 w x]
              calc c / √(4 * M.γ1d * (x - x0))
                  = ∫ _ in {w | M.gStar w = x0}, gaussianPDFReal 0 1 B / √(4 * M.γ1d * (x - x0)) ∂(stdW d') := by
                    rw [setIntegral_const, smul_eq_mul, ← hpdef, hc, mul_div_assoc]
                _ ≤ ∫ w in {w | M.gStar w = x0}, M.Qx x w ∂(stdW d') :=
                    setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) (hA2Qx x).integrableOn hSm hpt
                _ ≤ ∫ w, M.Qx x w ∂(stdW d') :=
                    setIntegral_le_integral (hA2Qx x) (Filter.Eventually.of_forall (hQx0 x))
                _ = EQ M x := rfl
            obtain ⟨δ', hδ', hδ'c⟩ := Metric.continuousAt_iff.mp (hEQd.continuous.continuousAt (x := x0)) 1 one_pos
            obtain ⟨K, hK⟩ : ∃ K, K = |EQ M x0| + 2 := ⟨_, rfl⟩
            have hK0 : 0 < K := by rw [hK]; linarith only [abs_nonneg (EQ M x0)]
            obtain ⟨t, ht⟩ : ∃ t, t = min (min (δ' / 2) (1 / 2)) ((c / K) ^ 2 / (4 * M.γ1d)) := ⟨_, rfl⟩
            have hγ4 : (0:ℝ) < 4 * M.γ1d := by linarith only [hγ]
            have hcK : 0 < c / K := div_pos hc0 hK0
            have ht0 : 0 < t := by
              rw [ht]; exact lt_min (lt_min (by linarith only [hδ']) (by norm_num)) (div_pos (pow_pos hcK 2) hγ4)
            have ht1 : t ≤ δ' / 2 := by rw [ht]; exact (min_le_left _ _).trans (min_le_left _ _)
            have ht2 : t ≤ 1 / 2 := by rw [ht]; exact (min_le_left _ _).trans (min_le_right _ _)
            have ht3 : t ≤ (c / K) ^ 2 / (4 * M.γ1d) := by rw [ht]; exact min_le_right _ _
            have hlo := hlow (x0 + t) (by linarith only [ht0]) (by linarith only [ht2])
            have hsq : √(4 * M.γ1d * (x0 + t - x0)) ≤ c / K := by
              rw [show x0 + t - x0 = t by ring]
              calc √(4 * M.γ1d * t) ≤ √((c / K) ^ 2) := by
                    apply Real.sqrt_le_sqrt
                    have := mul_le_mul_of_nonneg_left ht3 hγ4.le
                    rwa [mul_div_cancel₀ _ hγ4.ne'] at this
                _ = c / K := Real.sqrt_sq hcK.le
            have hspos : 0 < √(4 * M.γ1d * (x0 + t - x0)) :=
              Real.sqrt_pos.mpr (mul_pos hγ4 (by linarith only [ht0]))
            have hge : K ≤ c / √(4 * M.γ1d * (x0 + t - x0)) := by
              have := div_le_div_of_nonneg_left hc0.le hspos hsq
              rwa [div_div_cancel₀ hc0.ne'] at this
            have hd := hδ'c (x := x0 + t) (by
              rw [Real.dist_eq, show x0 + t - x0 = t by ring, abs_of_pos ht0]; linarith only [ht1, hδ'])
            rw [Real.dist_eq] at hd
            have := (abs_lt.mp hd).2
            linarith only [this, hge, hlo, hK, le_abs_self (EQ M x0)]
          -- B2b: continuity of Q(·, w) off the level set
          have hcont : ∀ x0 w, M.gStar w ≠ x0 → ContinuousAt (fun x => M.Qx x w) x0 := by
            clear hQxm hQym hq1 hq2 hQy0 hQyle hQx0 hlevel
            intro x0 w hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hev : ∀ᶠ x in 𝓝 x0, M.gStar w < x := eventually_gt_nhds hlt
              have hφ : Continuous (gaussianPDFReal 0 1) := by
                rw [gaussianPDFReal_def]; fun_prop
              have hpos : 0 < M.δ1d ^ 2 + 4 * M.γ1d * (x0 - M.xi1 w) := by
                have h4 : 0 < 4 * M.γ1d := by linarith only [hγ]
                have h1 := mul_lt_mul_of_pos_left hlt h4
                have h2 : 4 * M.γ1d * (M.δ1d ^ 2 / (4 * M.γ1d)) = M.δ1d ^ 2 :=
                  mul_div_cancel₀ _ h4.ne'
                unfold DeltaGamma.gStar at h1
                rw [mul_sub, h2] at h1
                linarith only [h1]
              have hlamc : Continuous (fun x => M.lam w x) := by
                unfold DeltaGamma.lam; fun_prop
              have hlam0 : M.lam w x0 ≠ 0 := by
                unfold DeltaGamma.lam; exact (Real.sqrt_pos.mpr hpos).ne'
              have hr1 : Continuous (fun x => M.r1 w x) := by
                unfold DeltaGamma.r1; exact (continuous_const.sub hlamc).div_const _
              have hr2 : Continuous (fun x => M.r2 w x) := by
                unfold DeltaGamma.r2; exact (continuous_const.add hlamc).div_const _
              have hc : ContinuousAt (fun x => gaussianPDFReal 0 1 (M.r1 w x) / M.lam w x
                  + gaussianPDFReal 0 1 (M.r2 w x) / M.lam w x) x0 :=
                (((hφ.comp hr1).continuousAt).div hlamc.continuousAt hlam0).add
                  (((hφ.comp hr2).continuousAt).div hlamc.continuousAt hlam0)
              refine hc.congr ?_
              filter_upwards [hev] with x hx
              simp only [DeltaGamma.Qx, DeltaGamma.q1, DeltaGamma.q2, if_pos hx]
            · have hev : ∀ᶠ x in 𝓝 x0, x < M.gStar w := eventually_lt_nhds hgt
              refine (continuousAt_const (y := (0 : ℝ))).congr ?_
              filter_upwards [hev] with x hx
              simp only [DeltaGamma.Qx, DeltaGamma.q1, DeltaGamma.q2, if_neg (not_lt.mpr hx.le), add_zero]
          -- B2c: uniform integrability on compacts
          have hUI : ∀ R : ℝ, ∀ η > 0, ∃ T > 0, ∀ x, |x| ≤ R →
              ∫ w, max (M.Qx x w - T) 0 ∂(stdW d') ≤ η := by
            clear hq1 hq2 hQy0 hQyle hQym hQxm hγ hFc hA1 hv hc hlaw hS hn1 hn2 hα hβ
            have gen : ∀ (μ : Measure (Fin d' → ℝ)) [IsProbabilityMeasure μ] (Q : ℝ → (Fin d' → ℝ) → ℝ)
                (Nl : ℝ → Set (Fin d' → ℝ)), (∀ x w, 0 ≤ Q x w) → (∀ x, Integrable (Q x) μ) →
                Continuous (fun x => ∫ w, Q x w ∂μ) → (∀ x0, μ (Nl x0) = 0) →
                (∀ x0 w, w ∉ Nl x0 → ContinuousAt (fun x => Q x w) x0) →
                ∀ R : ℝ, ∀ η > 0, ∃ T > 0, ∀ x, |x| ≤ R → ∫ w, max (Q x w - T) 0 ∂μ ≤ η := by
              intro μ _ Q Nl hQ0 hint hEc hN hc
              intro R η hη
              by_contra hcon
              push_neg at hcon
              choose x hxR hx using fun j : ℕ => hcon ((j : ℝ) + 1) (by positivity)
              obtain ⟨xs, -, φ, hφ, hlim⟩ := (isCompact_Icc (a := -R) (b := R)).tendsto_subseq
                (x := x) (fun j => abs_le.mp (hxR j))
              have hae : ∀ᵐ w ∂μ, Tendsto (fun j => Q (x (φ j)) w) atTop (𝓝 (Q xs w)) := by
                filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hN xs)] with w hw
                exact (hc xs w hw).tendsto.comp hlim
              have hT : Tendsto (fun j => ((φ j : ℕ) : ℝ) + 1) atTop atTop :=
                tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
              -- three pieces
              have hE : Tendsto (fun j => ∫ w, Q (x (φ j)) w ∂μ - ∫ w, Q xs w ∂μ) atTop (𝓝 0) := by
                have := ((hEc.tendsto xs).comp hlim).sub_const (∫ w, Q xs w ∂μ)
                simp only [sub_self] at this
                exact this
              have hA : Tendsto (fun j => ∫ w, max (Q xs w - Q (x (φ j)) w) 0 ∂μ) atTop (𝓝 0) := by
                have := tendsto_integral_of_dominated_convergence (μ := μ) (F := fun j w => max (Q xs w - Q (x (φ j)) w) 0)
                  (f := fun _ => (0 : ℝ)) (Q xs)
                  (fun j => ((hint xs).sub (hint (x (φ j)))).pos_part.aestronglyMeasurable) (hint xs)
                  (fun j => Eventually.of_forall fun w => by
                    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
                    exact max_le (by linarith only [hQ0 (x (φ j)) w]) (hQ0 xs w))
                  (by
                    filter_upwards [hae] with w hw
                    have := ((tendsto_const_nhds (x := Q xs w)).sub hw).max (tendsto_const_nhds (x := (0:ℝ)))
                    simpa only [sub_self, max_self] using this)
                simpa only [integral_zero] using this
              have hB : Tendsto (fun j => ∫ w, max (Q xs w - (((φ j : ℕ) : ℝ) + 1)) 0 ∂μ) atTop (𝓝 0) := by
                have := tendsto_integral_of_dominated_convergence (μ := μ)
                  (F := fun j w => max (Q xs w - (((φ j : ℕ) : ℝ) + 1)) 0)
                  (f := fun _ => (0 : ℝ)) (Q xs)
                  (fun j => ((hint xs).sub (integrable_const _)).pos_part.aestronglyMeasurable) (hint xs)
                  (fun j => Eventually.of_forall fun w => by
                    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
                    exact max_le (by linarith only [(φ j : ℕ).cast_nonneg (α := ℝ)]) (hQ0 xs w))
                  (Eventually.of_forall fun w => by
                    refine tendsto_const_nhds.congr' ?_
                    filter_upwards [hT.eventually_gt_atTop (Q xs w)] with j hj
                    exact (max_eq_right (by linarith only [hj])).symm)
                simpa only [integral_zero] using this
              have hup : Tendsto (fun j => (∫ w, Q (x (φ j)) w ∂μ - ∫ w, Q xs w ∂μ)
                  + 2 * ∫ w, max (Q xs w - Q (x (φ j)) w) 0 ∂μ
                  + ∫ w, max (Q xs w - (((φ j : ℕ) : ℝ) + 1)) 0 ∂μ) atTop (𝓝 0) := by
                simpa using (hE.add (hA.const_mul 2)).add hB
              have hle : ∀ j, ∫ w, max (Q (x (φ j)) w - (((φ j : ℕ) : ℝ) + 1)) 0 ∂μ ≤
                  (∫ w, Q (x (φ j)) w ∂μ - ∫ w, Q xs w ∂μ)
                  + 2 * ∫ w, max (Q xs w - Q (x (φ j)) w) 0 ∂μ
                  + ∫ w, max (Q xs w - (((φ j : ℕ) : ℝ) + 1)) 0 ∂μ := by
                intro j
                set T : ℝ := ((φ j : ℕ) : ℝ) + 1
                have i1 := hint (x (φ j))
                have i2 := hint xs
                have i3 : Integrable (fun w => max (Q xs w - Q (x (φ j)) w) 0) μ := (i2.sub i1).pos_part
                have i4 : Integrable (fun w => max (Q xs w - T) 0) μ := (i2.sub (integrable_const T)).pos_part
                have i5 : Integrable (fun w => max (Q (x (φ j)) w - T) 0) μ :=
                  (i1.sub (integrable_const T)).pos_part
                have j1 : Integrable (fun w => Q (x (φ j)) w - Q xs w) μ := i1.sub i2
                have j2 : Integrable (fun w => 2 * max (Q xs w - Q (x (φ j)) w) 0) μ := i3.const_mul 2
                have j12 : Integrable (fun w => Q (x (φ j)) w - Q xs w + 2 * max (Q xs w - Q (x (φ j)) w) 0) μ :=
                  j1.add j2
                have key : ∫ w, max (Q (x (φ j)) w - T) 0 ∂μ ≤ ∫ w, (Q (x (φ j)) w - Q xs w
                    + 2 * max (Q xs w - Q (x (φ j)) w) 0) + max (Q xs w - T) 0 ∂μ :=
                  integral_mono i5 (j12.add i4) (fun w => ?_)
                · rw [integral_add j12 i4, integral_add j1 j2, integral_sub i1 i2, integral_const_mul] at key
                  exact key
                rcases le_total (Q xs w) (Q (x (φ j)) w) with h | h
                · rw [max_eq_right (by linarith only [h] : Q xs w - Q (x (φ j)) w ≤ 0)]
                  exact max_le (by linarith only [le_max_left (Q xs w - T) 0])
                    (by linarith only [h, le_max_right (Q xs w - T) 0])
                · rw [max_eq_left (by linarith only [h] : 0 ≤ Q xs w - Q (x (φ j)) w)]
                  exact max_le (by linarith only [h, le_max_left (Q xs w - T) 0])
                    (by linarith only [h, le_max_right (Q xs w - T) 0])
              have hlow : Tendsto (fun j => ∫ w, max (Q (x (φ j)) w - (((φ j : ℕ) : ℝ) + 1)) 0 ∂μ) atTop (𝓝 0) :=
                tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
                  (fun j => integral_nonneg fun w => le_max_right _ _) hle
              have hev := hlow.eventually (gt_mem_nhds hη)
              obtain ⟨j, hj⟩ := hev.exists
              exact absurd (hx (φ j)) (not_lt.mpr hj.le)
            exact gen (stdW d') M.Qx (fun x0 => {w | M.gStar w = x0}) hQx0 hA2Qx hEQd.continuous hlevel
              (fun x0 w hw => hcont x0 w hw)
          -- B3: truncated weak LLN on the product space
          have hWLLN : ∀ (f : ℝ → (Fin d' → ℝ) → ℝ), Measurable (fun p : ℝ × (Fin d' → ℝ) => f p.1 p.2) →
              (∀ x w, 0 ≤ f x w) → (∀ x, Integrable (f x) (stdW d')) →
              ∀ (x T ε : ℝ) (N : ℕ), 0 < T → 0 < ε → 0 < N →
              (Measure.pi (fun _ : Fin N => stdW d'))
                  {b | ε ≤ |(N : ℝ)⁻¹ * ∑ k, f x (b k) - ∫ w, f x w ∂(stdW d')|}
                ≤ ENNReal.ofReal (4 * T ^ 2 / (N * ε ^ 2) + 4 * (∫ w, max (f x w - T) 0 ∂(stdW d')) / ε) := by
            clear * - hstdW
            intro f hfm hf0 hfi x T ε N hT hε hN
            obtain ⟨μ, hμ⟩ : ∃ μ, μ = stdW d' := ⟨_, rfl⟩
            rw [← hμ] at hstdW hfi ⊢
            have hfxm : Measurable (f x) := hfm.comp measurable_prodMk_left
            obtain ⟨g, hg⟩ : ∃ g : (Fin d' → ℝ) → ℝ, g = fun w => min (f x w) T := ⟨_, rfl⟩
            obtain ⟨h, hh⟩ : ∃ h : (Fin d' → ℝ) → ℝ, h = fun w => max (f x w - T) 0 := ⟨_, rfl⟩
            have hgm : Measurable g := hg ▸ hfxm.min measurable_const
            have hhm : Measurable h := hh ▸ (hfxm.sub measurable_const).max measurable_const
            have hgb : ∀ w, g w ∈ Set.Icc 0 T := fun w => by
              rw [hg]; exact ⟨le_min (hf0 x w) hT.le, min_le_right _ _⟩
            have hh0 : ∀ w, 0 ≤ h w := fun w => by rw [hh]; exact le_max_right _ _
            have hgi : Integrable g μ :=
              (integrable_const T).mono' hgm.aestronglyMeasurable (Eventually.of_forall fun w => by
                rw [Real.norm_eq_abs, abs_of_nonneg (hgb w).1]; exact (hgb w).2)
            have hhi : Integrable h μ := hh ▸ ((hfi x).sub (integrable_const T)).pos_part
            have hfgh : ∀ w, f x w = g w + h w := fun w => by
              rw [hg, hh]; simp only
              rcases le_total (f x w) T with h1 | h1
              · rw [min_eq_left h1, max_eq_right (by linarith)]; ring
              · rw [min_eq_right h1, max_eq_left (by linarith)]; ring
            have hEf : ∫ w, f x w ∂μ = ∫ w, g w ∂μ + ∫ w, h w ∂μ := by
              rw [← integral_add hgi hhi]; exact integral_congr_ae (Eventually.of_forall hfgh)
            have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
            have hmean : ∀ φ : (Fin d' → ℝ) → ℝ, Integrable φ μ →
                ∫ b, (N : ℝ)⁻¹ * ∑ k, φ (b k) ∂(Measure.pi (fun _ : Fin N => μ)) = ∫ w, φ w ∂μ := by
              intro φ hφ
              rw [integral_const_mul, integral_finsetSum _ (fun k _ => integrable_comp_eval hφ)]
              rw [Finset.sum_congr rfl (fun k _ =>
                integral_comp_eval (μ := fun _ : Fin N => μ) (i := k) hφ.aestronglyMeasurable)]
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp
            set PP := Measure.pi (fun _ : Fin N => μ) with hPP
            -- split the event
            have hsub : {b : Fin N → Fin d' → ℝ | ε ≤ |(N : ℝ)⁻¹ * ∑ k, f x (b k) - ∫ w, f x w ∂μ|} ⊆
                {b | ε / 2 ≤ |(N : ℝ)⁻¹ * ∑ k, g (b k) - ∫ w, g w ∂μ|} ∪
                {b | ε / 2 ≤ |(N : ℝ)⁻¹ * ∑ k, h (b k) - ∫ w, h w ∂μ|} := by
              intro b hb
              simp only [Set.mem_ofPred_eq, Set.mem_union] at hb ⊢
              by_contra hcon
              push Not at hcon
              have e : (N : ℝ)⁻¹ * ∑ k, f x (b k) - ∫ w, f x w ∂μ =
                  ((N : ℝ)⁻¹ * ∑ k, g (b k) - ∫ w, g w ∂μ) + ((N : ℝ)⁻¹ * ∑ k, h (b k) - ∫ w, h w ∂μ) := by
                rw [hEf]; simp_rw [hfgh, Finset.sum_add_distrib]; ring
              rw [e] at hb
              linarith [abs_add_le ((N : ℝ)⁻¹ * ∑ k, g (b k) - ∫ w, g w ∂μ)
                ((N : ℝ)⁻¹ * ∑ k, h (b k) - ∫ w, h w ∂μ), hcon.1, hcon.2]
            -- Chebyshev part
            have hS1m : Measurable (fun b : Fin N → Fin d' → ℝ => (N : ℝ)⁻¹ * ∑ k, g (b k)) := by
              fun_prop
            have hS1b : ∀ b : Fin N → Fin d' → ℝ, (N : ℝ)⁻¹ * ∑ k, g (b k) ∈ Set.Icc 0 T := by
              intro b
              refine ⟨mul_nonneg (inv_nonneg.mpr hNpos.le) (Finset.sum_nonneg fun k _ => (hgb _).1), ?_⟩
              have : ∑ k, g (b k) ≤ ∑ _k : Fin N, T := Finset.sum_le_sum fun k _ => (hgb _).2
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
              rw [inv_mul_le_iff₀ hNpos]; exact this
            have hS1L : MemLp (fun b : Fin N → Fin d' → ℝ => (N : ℝ)⁻¹ * ∑ k, g (b k)) 2 PP :=
              memLp_of_bounded (Eventually.of_forall hS1b) hS1m.aestronglyMeasurable 2
            have hVar : variance (fun b : Fin N → Fin d' → ℝ => (N : ℝ)⁻¹ * ∑ k, g (b k)) PP ≤
                T ^ 2 / (4 * N) := by
              rw [variance_const_mul]
              have e2 : (fun b : Fin N → Fin d' → ℝ => ∑ k, g (b k)) = ∑ k : Fin N, fun b => g (b k) := by
                ext b; simp
              have hgL : MemLp g 2 μ := memLp_of_bounded (Eventually.of_forall hgb) hgm.aestronglyMeasurable 2
              rw [e2, hPP, variance_sum_pi (X := fun _ => g) (fun _ => hgL)]
              have hvg : variance g μ ≤ ((T - 0) / 2) ^ 2 :=
                variance_le_sq_of_bounded (Eventually.of_forall hgb) hgm.aemeasurable
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [inv_pow, ← div_eq_inv_mul, div_le_div_iff₀ (by positivity) (by positivity)]
              have : (N : ℝ) * variance g μ * (4 * N) ≤ (N : ℝ) * ((T - 0) / 2) ^ 2 * (4 * N) := by gcongr
              nlinarith
            have hC := meas_ge_le_variance_div_sq hS1L (c := ε / 2) (by linarith)
            rw [hmean g hgi] at hC
            have hP1 : PP {b | ε / 2 ≤ |(N : ℝ)⁻¹ * ∑ k, g (b k) - ∫ w, g w ∂μ|} ≤
                ENNReal.ofReal (4 * T ^ 2 / (N * ε ^ 2)) := by
              refine hC.trans (ENNReal.ofReal_le_ofReal ?_)
              calc variance (fun b : Fin N → Fin d' → ℝ => (N : ℝ)⁻¹ * ∑ k, g (b k)) PP / (ε / 2) ^ 2
                  ≤ T ^ 2 / (4 * N) / (ε / 2) ^ 2 := by gcongr
                _ = T ^ 2 / (N * ε ^ 2) := by field_simp; ring
                _ ≤ 4 * T ^ 2 / (N * ε ^ 2) := by gcongr; linarith [sq_nonneg T]
            -- Markov part
            have hS2i : Integrable (fun b : Fin N → Fin d' → ℝ => (N : ℝ)⁻¹ * ∑ k, h (b k)) PP :=
              (integrable_finsetSum _ (fun k _ => integrable_comp_eval hhi)).const_mul _
            have hEh0 : 0 ≤ ∫ w, h w ∂μ := integral_nonneg hh0
            have hS20 : ∀ b : Fin N → Fin d' → ℝ, 0 ≤ (N : ℝ)⁻¹ * ∑ k, h (b k) := fun b =>
              mul_nonneg (inv_nonneg.mpr hNpos.le) (Finset.sum_nonneg fun k _ => hh0 _)
            have hM := mul_meas_ge_le_integral_of_nonneg
              (f := fun b : Fin N → Fin d' → ℝ => |(N : ℝ)⁻¹ * ∑ k, h (b k) - ∫ w, h w ∂μ|)
              (μ := PP) (Eventually.of_forall fun b => abs_nonneg _)
              ((hS2i.sub (integrable_const _)).abs) (ε / 2)
            have hI : ∫ b, |(N : ℝ)⁻¹ * ∑ k, h (b k) - ∫ w, h w ∂μ| ∂PP ≤ 2 * ∫ w, h w ∂μ := by
              calc ∫ b, |(N : ℝ)⁻¹ * ∑ k, h (b k) - ∫ w, h w ∂μ| ∂PP
                  ≤ ∫ b, ((N : ℝ)⁻¹ * ∑ k, h (b k) + ∫ w, h w ∂μ) ∂PP := by
                    refine integral_mono (hS2i.sub (integrable_const _)).abs
                      (hS2i.add (integrable_const _)) fun b => ?_
                    rw [abs_le]; constructor <;> linarith [hS20 b]
                _ = 2 * ∫ w, h w ∂μ := by
                    rw [integral_add hS2i (integrable_const _), hmean h hhi, integral_const]
                    simp; ring
            have hP2 : PP {b | ε / 2 ≤ |(N : ℝ)⁻¹ * ∑ k, h (b k) - ∫ w, h w ∂μ|} ≤
                ENNReal.ofReal (4 * (∫ w, h w ∂μ) / ε) := by
              rw [← ofReal_measureReal]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [le_div_iff₀ hε]
              nlinarith
            calc PP {b | ε ≤ |(N : ℝ)⁻¹ * ∑ k, f x (b k) - ∫ w, f x w ∂μ|}
                ≤ PP {b | ε / 2 ≤ |(N : ℝ)⁻¹ * ∑ k, g (b k) - ∫ w, g w ∂μ|} +
                  PP {b | ε / 2 ≤ |(N : ℝ)⁻¹ * ∑ k, h (b k) - ∫ w, h w ∂μ|} :=
                  (measure_mono hsub).trans (measure_union_le _ _)
              _ ≤ ENNReal.ofReal (4 * T ^ 2 / (N * ε ^ 2)) + ENNReal.ofReal (4 * (∫ w, h w ∂μ) / ε) :=
                  add_le_add hP1 hP2
              _ = _ := by
                  rw [← ENNReal.ofReal_add (by positivity) (by positivity), hh]
          -- B4: measurability and tightness of the order statistic
          have hB4X : Measurable (fun q : (Fin d' → ℝ) × ℝ => M.X q.1 q.2) := by
            apply Continuous.measurable
            unfold DeltaGamma.X DeltaGamma.xi1
            fun_prop
          have hB4Z : ∀ i, Measurable (Z1 i) := fun i => measurable_fst.comp (hS.1 i)
          have hB4card : ∀ (N : ℕ) (x : Fin N → ℝ) (i : Fin N) (t : ℝ),
              ImpactInvesting.Portfolio.orderStat x i ≤ t ↔
                (i : ℕ) < (Finset.univ.filter (fun j => x j ≤ t)).card := by
            intro N x i t
            have hmono : Monotone (x ∘ Tuple.sort x) := Tuple.monotone_sort x
            have hc : (Finset.univ.filter (fun j => x j ≤ t)).card =
                (Finset.univ.filter (fun m => x (Tuple.sort x m) ≤ t)).card := by
              apply Finset.card_equiv (Tuple.sort x).symm
              intro j; simp
            rw [hc]
            unfold ImpactInvesting.Portfolio.orderStat
            constructor
            · intro h
              have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun m => x (Tuple.sort x m) ≤ t) := by
                intro m hm
                simp only [Finset.mem_Iic] at hm
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact le_trans (hmono hm) h
              have := Finset.card_le_card hsub
              rw [Fin.card_Iic] at this
              omega
            · intro h
              by_contra hlt
              push_neg at hlt
              have hsub : Finset.univ.filter (fun m => x (Tuple.sort x m) ≤ t) ⊆ Finset.Iio i := by
                intro m hm
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
                simp only [Finset.mem_Iio]
                by_contra hmi
                push_neg at hmi
                have := hmono hmi
                simp only [Function.comp] at this
                linarith
              have := Finset.card_le_card hsub
              rw [Fin.card_Iio] at this
              omega
          have hOSm : ∀ (N : ℕ) (i : Fin N),
              Measurable (fun x : Fin N → ℝ => ImpactInvesting.Portfolio.orderStat x i) := by
            intro N i
            apply measurable_of_Iic
            intro t
            have : (fun x : Fin N → ℝ => ImpactInvesting.Portfolio.orderStat x i) ⁻¹' Set.Iic t
                = {x | (i : ℕ) < ∑ j, (if x j ≤ t then 1 else 0 : ℕ)} := by
              ext x
              simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_setOf_eq, hB4card, Finset.sum_boole,
                Nat.cast_id]
            rw [this]
            refine measurableSet_lt measurable_const ?_
            refine Finset.measurable_sum _ fun j _ => ?_
            exact Measurable.ite (measurableSet_le (measurable_pi_apply j) measurable_const)
              measurable_const measurable_const
          have hVmG : ∀ (S : Type) [MeasurableSpace S] (Z : ℕ → S → (Fin d' → ℝ) × ℝ),
              (∀ i, Measurable (Z i)) → ∀ n, Measurable (vTilde M Z α n) := by
            intro S _ Z hZ n
            unfold vTilde
            by_cases h : 0 < n
            · simp only [dif_pos h]
              exact (hOSm n _).comp (measurable_pi_lambda _ fun i => hB4X.comp (hZ i))
            · simp only [dif_neg h]; exact measurable_const
          have hVm : ∀ n, Measurable (vTilde M Z1 α n) := by
            intro n
            unfold vTilde
            by_cases h : 0 < n
            · simp only [dif_pos h]
              exact (hOSm n _).comp (measurable_pi_lambda _ fun i => hB4X.comp (hB4Z i))
            · simp only [dif_neg h]; exact measurable_const
          have htight : ∀ δ > 0, ∃ R : ℝ, ∀ n, P {ω | R < |vTilde M Z1 α n ω|} ≤ ENNReal.ofReal δ := by
            classical
            intro δ hδ
            obtain ⟨hα0, hα1⟩ := hα
            haveI : IsProbabilityMeasure (lawZ d') := by unfold lawZ; infer_instance
            have hlawZ1 : ∀ i, P.map (Z1 i) = lawZ d' := by
              intro i
              have h1 := hS.2.2 i
              have : P.map (Z1 i) = (P.map (fun ω => (Z1 i ω, W2 i ω))).map Prod.fst := by
                rw [Measure.map_map measurable_fst (hS.1 i)]; rfl
              rw [this, h1, Measure.map_fst_prod]; simp
            have hmarkov : ∀ (n : ℕ) (S : Set ((Fin d' → ℝ) × ℝ)), MeasurableSet S → ∀ c : ℝ, 0 < c →
                P.real {ω | c ≤ ((Finset.univ.filter (fun j : Fin n => Z1 j ω ∈ S)).card : ℝ)}
                  ≤ n * (lawZ d').real S / c := by
              intro n S hSm c hc
              have hI : ∀ j : Fin n, Integrable (fun ω => (Z1 j ⁻¹' S).indicator (1 : Ω → ℝ) ω) P :=
                fun j => (integrable_const (1 : ℝ)).indicator (hB4Z j hSm)
              have hcnt : ∀ ω, ((Finset.univ.filter (fun j : Fin n => Z1 j ω ∈ S)).card : ℝ)
                  = ∑ j : Fin n, (Z1 j ⁻¹' S).indicator (1 : Ω → ℝ) ω := by
                intro ω; simp [Set.indicator_apply]
              have h1 := mul_meas_ge_le_integral_of_nonneg (μ := P)
                (f := fun ω => ∑ j : Fin n, (Z1 j ⁻¹' S).indicator (1 : Ω → ℝ) ω)
                (Filter.Eventually.of_forall fun ω => Finset.sum_nonneg fun j _ =>
                  Set.indicator_nonneg (fun _ _ => zero_le_one) _)
                (integrable_finset_sum _ fun j _ => hI j) c
              rw [integral_finset_sum _ fun j _ => hI j] at h1
              have h2 : ∀ j : Fin n, ∫ ω, (Z1 j ⁻¹' S).indicator (1 : Ω → ℝ) ω ∂P = (lawZ d').real S := by
                intro j
                rw [integral_indicator_one (hB4Z j hSm), measureReal_def, measureReal_def,
                  ← Measure.map_apply (hB4Z j) hSm, hlawZ1 j]
              simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
              simp_rw [hcnt]
              rw [le_div_iff₀ hc]; linarith
            -- choose R
            have hlim : ∀ (s : ℕ → Set ((Fin d' → ℝ) × ℝ)), (∀ m, MeasurableSet (s m)) → Antitone s →
                (∀ q, ∃ m, q ∉ s m) → ∀ ε > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀, (lawZ d').real (s m) ≤ ε := by
              intro s hsm hanti hempty ε hε
              have ht := tendsto_measure_iInter_atTop (μ := lawZ d') (fun m => (hsm m).nullMeasurableSet)
                hanti ⟨0, measure_ne_top _ _⟩
              have hI : (⋂ m, s m) = ∅ := by
                ext q; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
                exact hempty q
              rw [hI, measure_empty] at ht
              obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 ht
                (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε))
              exact ⟨m₀, fun m hm => ENNReal.toReal_le_of_le_ofReal hε.le (hm₀ m hm)⟩
            obtain ⟨mU, hmU⟩ := hlim (fun m => {q | (m : ℝ) < M.X q.1 q.2})
              (fun m => measurableSet_lt measurable_const hB4X)
              (fun a b hab q hq => by
                have : (a : ℝ) ≤ b := by exact_mod_cast hab
                simp only [Set.mem_setOf_eq] at hq ⊢; linarith)
              (fun q => ⟨⌈M.X q.1 q.2⌉₊, fun h => by
                have := Nat.le_ceil (M.X q.1 q.2); simp only [Set.mem_setOf_eq] at h; linarith⟩)
              (δ * (1 - α) / 2) (by nlinarith)
            obtain ⟨mL, hmL⟩ := hlim (fun m => {q | M.X q.1 q.2 ≤ -(m : ℝ)})
              (fun m => measurableSet_le hB4X measurable_const)
              (fun a b hab q hq => by
                have : (a : ℝ) ≤ b := by exact_mod_cast hab
                simp only [Set.mem_setOf_eq] at hq ⊢; linarith)
              (fun q => ⟨⌈-M.X q.1 q.2⌉₊ + 1, fun h => by
                have := Nat.le_ceil (-M.X q.1 q.2); simp only [Set.mem_setOf_eq] at h
                push_cast at h; linarith⟩)
              (δ * α / 2) (by nlinarith)
            refine ⟨(max mU mL : ℕ), fun n => ?_⟩
            set R : ℝ := ((max mU mL : ℕ) : ℝ) with hRdef
            have hR0 : 0 ≤ R := Nat.cast_nonneg _
            have hU := hmU (max mU mL) (le_max_left _ _)
            have hL := hmL (max mU mL) (le_max_right _ _)
            rw [← hRdef] at hU hL
            rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ.le, ← measureReal_def]
            by_cases hn : 0 < n
            swap
            · have : {ω | R < |vTilde M Z1 α n ω|} = ∅ := by
                ext ω; simp only [vTilde, dif_neg hn, abs_zero, Set.mem_setOf_eq,
                  Set.mem_empty_iff_false, iff_false, not_lt]; exact hR0
              rw [this, measureReal_empty]; exact hδ.le
            set k : Fin n := CoVaRMC.Batching.rankIdx α n hn with hk
            have hkval : (k : ℕ) = min (⌈α * n⌉₊ - 1) (n - 1) := rfl
            have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
            have hceil1 : 1 ≤ ⌈α * n⌉₊ := Nat.one_le_iff_ne_zero.2 (by
              rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
            have hceiln : ⌈α * n⌉₊ ≤ n := Nat.ceil_le.2 (by nlinarith)
            have hkeq : (k : ℕ) + 1 = ⌈α * n⌉₊ := by rw [hkval]; omega
            have hklt : (k : ℝ) < α * n := by
              have h1 := Nat.ceil_lt_add_one (show 0 ≤ α * n by positivity)
              have h2 : ((k : ℕ) : ℝ) + 1 = (⌈α * n⌉₊ : ℝ) := by exact_mod_cast hkeq
              linarith
            have hkge : α * n ≤ (k : ℝ) + 1 := by
              have h2 : ((k : ℕ) : ℝ) + 1 = (⌈α * n⌉₊ : ℝ) := by exact_mod_cast hkeq
              rw [h2]; exact Nat.le_ceil _
            have hV : ∀ ω, vTilde M Z1 α n ω =
                ImpactInvesting.Portfolio.orderStat (fun i : Fin n => M.X (Z1 i ω).1 (Z1 i ω).2) k := by
              intro ω; simp only [vTilde, dif_pos hn]; rfl
            have hsubU : {ω | R < vTilde M Z1 α n ω} ⊆ {ω | (1 - α) * n ≤
                ((Finset.univ.filter (fun j : Fin n => Z1 j ω ∈ {q | R < M.X q.1 q.2})).card : ℝ)} := by
              intro ω hω
              simp only [Set.mem_setOf_eq, hV] at hω ⊢
              have h1 : ¬ ((k : ℕ) < (Finset.univ.filter
                  (fun j : Fin n => M.X (Z1 j ω).1 (Z1 j ω).2 ≤ R)).card) := by
                rw [← hB4card]; exact not_le.2 hω
              have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
                (fun j : Fin n => M.X (Z1 j ω).1 (Z1 j ω).2 ≤ R)
              simp only [Finset.card_univ, Fintype.card_fin, not_le] at h2
              have h3 : (n : ℝ) ≤ (k : ℝ) + ((Finset.univ.filter
                  (fun j : Fin n => R < M.X (Z1 j ω).1 (Z1 j ω).2)).card : ℝ) := by
                have : n ≤ (k : ℕ) + (Finset.univ.filter
                  (fun j : Fin n => R < M.X (Z1 j ω).1 (Z1 j ω).2)).card := by omega
                exact_mod_cast this
              nlinarith
            have hsubL : {ω | vTilde M Z1 α n ω < -R} ⊆ {ω | α * n ≤
                ((Finset.univ.filter (fun j : Fin n => Z1 j ω ∈ {q | M.X q.1 q.2 ≤ -R})).card : ℝ)} := by
              intro ω hω
              simp only [Set.mem_setOf_eq, hV] at hω ⊢
              have h1 := (hB4card _ _ k (-R)).1 hω.le
              have h3 : (k : ℝ) + 1 ≤ ((Finset.univ.filter
                  (fun j : Fin n => M.X (Z1 j ω).1 (Z1 j ω).2 ≤ -R)).card : ℝ) := by
                exact_mod_cast h1
              linarith
            have hsub : {ω | R < |vTilde M Z1 α n ω|} ⊆
                {ω | R < vTilde M Z1 α n ω} ∪ {ω | vTilde M Z1 α n ω < -R} := by
              intro ω hω
              simp only [Set.mem_setOf_eq, Set.mem_union] at hω ⊢
              rcases lt_abs.1 hω with h | h
              · exact Or.inl h
              · exact Or.inr (by linarith)
            have hMU := hmarkov n {q | R < M.X q.1 q.2} (measurableSet_lt measurable_const hB4X)
              ((1 - α) * n) (by nlinarith)
            have hML := hmarkov n {q | M.X q.1 q.2 ≤ -R} (measurableSet_le hB4X measurable_const)
              (α * n) (by positivity)
            have e1 : (n : ℝ) * (lawZ d').real {q | R < M.X q.1 q.2} / ((1 - α) * n) ≤ δ / 2 := by
              rw [div_le_iff₀ (by nlinarith)]
              have := mul_le_mul_of_nonneg_left hU hnpos.le
              nlinarith
            have e2 : (n : ℝ) * (lawZ d').real {q | M.X q.1 q.2 ≤ -R} / (α * n) ≤ δ / 2 := by
              rw [div_le_iff₀ (by positivity)]
              have := mul_le_mul_of_nonneg_left hL hnpos.le
              nlinarith
            calc P.real {ω | R < |vTilde M Z1 α n ω|}
                ≤ P.real ({ω | R < vTilde M Z1 α n ω} ∪ {ω | vTilde M Z1 α n ω < -R}) :=
                  measureReal_mono hsub
              _ ≤ P.real {ω | R < vTilde M Z1 α n ω} + P.real {ω | vTilde M Z1 α n ω < -R} :=
                  measureReal_union_le _ _
              _ ≤ δ / 2 + δ / 2 := by
                  gcongr
                  · exact (measureReal_mono hsubU).trans (hMU.trans e1)
                  · exact (measureReal_mono hsubL).trans (hML.trans e2)
              _ = δ := by ring
          -- B5: independence of the two stages
          have hWm : ∀ N : ℕ, Measurable (fun ω (k : Fin N) => W2 k ω) := fun N =>
            measurable_pi_lambda _ (fun k => (hS.1 k).snd)
          have hAB : ∀ L : ℕ, P.map (fun ω => ((fun i : Fin L => Z1 i ω), (fun i : Fin L => W2 i ω))) =
              (Measure.pi (fun _ : Fin L => lawZ d')).prod (Measure.pi (fun _ : Fin L => stdW d')) := by
            clear hVmG hWm
            intro L
            haveI : IsProbabilityMeasure (lawZ d') := by unfold lawZ; infer_instance
            have hind' : iIndepFun (fun (i : Fin L) ω => (Z1 i ω, W2 i ω)) P :=
              hS.2.1.precomp Fin.val_injective
            have hU : P.map (fun ω (i : Fin L) => (Z1 i ω, W2 i ω)) =
                Measure.pi (fun _ : Fin L => (lawZ d').prod (stdW d')) := by
              rw [(iIndepFun_iff_map_fun_eq_pi_map (f := fun (i : Fin L) ω => (Z1 i ω, W2 i ω)) (fun i => (hS.1 i).aemeasurable)).1 hind']
              congr 1; funext i; exact hS.2.2 i
            have hUm : Measurable (fun ω (i : Fin L) => (Z1 i ω, W2 i ω)) :=
              measurable_pi_lambda _ (fun i => hS.1 i)
            have := (measurePreserving_arrowProdEquivProdArrow ((Fin d' → ℝ) × ℝ) (Fin d' → ℝ) (Fin L)
              (fun _ => lawZ d') (fun _ => stdW d')).map_eq
            rw [← this, ← hU, Measure.map_map (MeasurableEquiv.measurable _) hUm]
            rfl
          have hlawW : ∀ N : ℕ, P.map (fun ω (k : Fin N) => W2 k ω) = Measure.pi (fun _ => stdW d') := by
            clear hVmG
            intro N
            haveI : IsProbabilityMeasure (lawZ d') := by unfold lawZ; infer_instance
            have h1 := congrArg (fun μ => μ.map Prod.snd) (hAB N)
            have hAm : Measurable (fun ω (i : Fin N) => Z1 i ω) :=
              measurable_pi_lambda _ (fun k => (hS.1 k).fst)
            rw [Measure.map_map measurable_snd (hAm.prodMk (hWm N))] at h1
            rw [Measure.map_snd_prod, measure_univ, one_smul] at h1
            exact h1
          have hind : ∀ n N : ℕ, IndepFun (vTilde M Z1 α n) (fun ω (k : Fin N) => W2 k ω) P := by
            intro n N
            haveI : IsProbabilityMeasure (lawZ d') := by unfold lawZ; infer_instance
            have hAm : Measurable (fun ω (i : Fin (n + N)) => Z1 i ω) :=
              measurable_pi_lambda _ (fun k => (hS.1 k).fst)
            have hBm : Measurable (fun ω (i : Fin (n + N)) => W2 i ω) := hWm (n + N)
            have hIAB : IndepFun (fun ω (i : Fin (n + N)) => Z1 i ω) (fun ω (i : Fin (n + N)) => W2 i ω) P := by
              rw [indepFun_iff_map_prod_eq_prod_map_map hAm.aemeasurable hBm.aemeasurable, hAB]
              congr 1
              · have h1 := congrArg (fun μ => μ.map Prod.fst) (hAB (n + N))
                rw [Measure.map_map measurable_fst (hAm.prodMk hBm), Measure.map_fst_prod, measure_univ,
                  one_smul] at h1
                exact h1.symm
              · exact (hlawW (n + N)).symm
            let Z' : ℕ → (Fin (n + N) → (Fin d' → ℝ) × ℝ) → (Fin d' → ℝ) × ℝ :=
              fun i a => if h : i < n + N then a ⟨i, h⟩ else 0
            have hZ' : ∀ i, Measurable (Z' i) := by
              intro i
              by_cases h : i < n + N
              · simp only [Z', h, dif_pos]; exact measurable_pi_apply _
              · simp only [Z', h, dif_neg, not_false_eq_true]; exact measurable_const
            have hG := hVmG _ Z' hZ' n
            have hH : Measurable (fun (b : Fin (n + N) → Fin d' → ℝ) (k : Fin N) =>
                b (Fin.castLE (by omega) k)) := measurable_pi_lambda _ (fun k => measurable_pi_apply _)
            have h := hIAB.comp hG hH
            have e : vTilde M Z1 α n = vTilde M Z' α n ∘ (fun ω (i : Fin (n + N)) => Z1 i ω) := by
              funext ω
              simp only [Function.comp, vTilde]
              split_ifs with hn
              · congr 1
                funext i
                have : (i : ℕ) < n + N := by omega
                simp only [Z', this, dif_pos]
              · rfl
            rw [e]
            exact h
          -- B6: assembly
          have key : ∀ (f : ℝ → (Fin d' → ℝ) → ℝ), Measurable (fun p : ℝ × (Fin d' → ℝ) => f p.1 p.2) →
              (∀ x w, 0 ≤ f x w) → (∀ x, Integrable (f x) (stdW d')) →
              (∀ x T, 0 < T → ∫ w, max (f x w - T) 0 ∂(stdW d') ≤ ∫ w, max (M.Qx x w - T) 0 ∂(stdW d')) →
              TendstoInMeasure P (fun ν ω => (n2 ν : ℝ)⁻¹ * ∑ k ∈ Finset.range (n2 ν),
                  f (vTilde M Z1 α (n1 ν) ω) (W2 k ω)
                - ∫ w, f (vTilde M Z1 α (n1 ν) ω) w ∂(stdW d')) atTop (fun _ => 0) := by
            intro f hfm hf0 hfi hftail
            rw [tendstoInMeasure_iff_dist]
            intro ε hε
            rw [ENNReal.tendsto_nhds_zero]
            intro δ' hδ'
            obtain ⟨r, -, hr0, hrδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ'
            have hr : 0 < r := ENNReal.ofReal_pos.mp hr0
            set δ := r / 2 with hδdef
            have hδ : 0 < δ := by rw [hδdef]; linarith only [hr]
            obtain ⟨R, hR⟩ := htight δ hδ
            obtain ⟨T, hT, hTx⟩ := hUI R (δ * ε / 8) (by have := mul_pos hδ hε; linarith only [this])
            obtain ⟨N0, hN0⟩ := exists_nat_gt (8 * T ^ 2 / (ε ^ 2 * δ))
            filter_upwards [hn2.eventually_ge_atTop (N0 + 1)] with ν hν
            refine le_trans ?_ hrδ.le
            -- the measurable integral map
            have hEm : Measurable (fun x => ∫ w, f x w ∂(stdW d')) :=
              (hfm.stronglyMeasurable.integral_prod_right' (ν := stdW d')).measurable
            set N := n2 ν with hNdef
            set n := n1 ν with hndef
            have hNpos : 0 < N := by omega
            let S : Set (ℝ × (Fin N → Fin d' → ℝ)) :=
              {p | ε ≤ |(N : ℝ)⁻¹ * ∑ k, f p.1 (p.2 k) - ∫ w, f p.1 w ∂(stdW d')|}
            have hSm : MeasurableSet S := by
              refine measurableSet_le measurable_const ?_
              refine Measurable.abs (Measurable.sub (Measurable.const_mul ?_ _) (hEm.comp measurable_fst))
              refine Finset.measurable_sum _ fun k _ => ?_
              exact hfm.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))
            have hset : {ω | ε ≤ dist ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
                  f (vTilde M Z1 α n ω) (W2 k ω) - ∫ w, f (vTilde M Z1 α n ω) w ∂(stdW d')) 0}
                = (fun ω => (vTilde M Z1 α n ω, fun k : Fin N => W2 k ω)) ⁻¹' S := by
              ext ω
              simp only [Set.mem_setOf_eq, Set.mem_preimage, S, Real.dist_eq, sub_zero]
              rw [Finset.sum_range (fun k => f (vTilde M Z1 α n ω) (W2 k ω))]
            rw [hset, ← Measure.map_apply ((hVm n).prodMk (hWm N)) hSm,
              (indepFun_iff_map_prod_eq_prod_map_map (hVm n).aemeasurable (hWm N).aemeasurable).mp
                (hind n N), hlawW N, Measure.prod_apply hSm]
            -- bound the integrand
            have hbd : ∀ x, (Measure.pi (fun _ : Fin N => stdW d')) (Prod.mk x ⁻¹' S) ≤
                Set.indicator {x : ℝ | R < |x|} (fun _ => (1 : ENNReal)) x + ENNReal.ofReal δ := by
              intro x
              by_cases hx : R < |x|
              · rw [Set.indicator_of_mem (show x ∈ {x : ℝ | R < |x|} from hx)]
                exact le_trans prob_le_one le_self_add
              · rw [Set.indicator_of_notMem (show x ∉ {x : ℝ | R < |x|} from hx), zero_add]
                refine le_trans (hWLLN f hfm hf0 hfi x T ε N hT hε hNpos) (ENNReal.ofReal_le_ofReal ?_)
                have h1 : ∫ w, max (f x w - T) 0 ∂(stdW d') ≤ δ * ε / 8 :=
                  le_trans (hftail x T hT) (hTx x (not_lt.mp hx))
                have h2 : 4 * (∫ w, max (f x w - T) 0 ∂(stdW d')) / ε ≤ δ / 2 := by
                  rw [div_le_iff₀ hε]; linarith only [h1]
                have hNr : (N0 : ℝ) + 1 ≤ N := by exact_mod_cast hν
                have hNr' : 8 * T ^ 2 / (ε ^ 2 * δ) < N := by linarith only [hN0, hNr]
                have hε2 : 0 < ε ^ 2 * δ := mul_pos (pow_pos hε 2) hδ
                have hN' : (0 : ℝ) < N := by exact_mod_cast hNpos
                have h3 : 4 * T ^ 2 / (N * ε ^ 2) ≤ δ / 2 := by
                  rw [div_lt_iff₀ hε2] at hNr'
                  rw [div_le_iff₀ (mul_pos hN' (pow_pos hε 2))]
                  nlinarith
                linarith only [h2, h3]
            calc ∫⁻ x, (Measure.pi (fun _ : Fin N => stdW d')) (Prod.mk x ⁻¹' S)
                    ∂(P.map (vTilde M Z1 α n))
                ≤ ∫⁻ x, (Set.indicator {x : ℝ | R < |x|} (fun _ => (1 : ENNReal)) x + ENNReal.ofReal δ)
                    ∂(P.map (vTilde M Z1 α n)) := lintegral_mono hbd
              _ = (P.map (vTilde M Z1 α n)) {x : ℝ | R < |x|} + ENNReal.ofReal δ := by
                  have hm : MeasurableSet {x : ℝ | R < |x|} := measurableSet_lt measurable_const measurable_abs
                  haveI : IsProbabilityMeasure (P.map (vTilde M Z1 α n)) :=
                    Measure.isProbabilityMeasure_map (hVm n).aemeasurable
                  rw [lintegral_add_right _ measurable_const, lintegral_indicator_const hm, one_mul, lintegral_const,
                    measure_univ, mul_one]
              _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ := by
                  gcongr
                  rw [Measure.map_apply (hVm n) (measurableSet_lt measurable_const measurable_abs)]
                  exact hR n
              _ = ENNReal.ofReal r := by
                  rw [← ENNReal.ofReal_add hδ.le hδ.le]; congr 1; rw [hδdef]; ring
          have hinty : ∀ x, Integrable (M.Qy y x) (stdW d') := fun x =>
            (hA2Qx x).mono' (hQym.comp measurable_prodMk_left).aestronglyMeasurable
              (Filter.Eventually.of_forall fun w => by
                rw [Real.norm_eq_abs, abs_of_nonneg (hQy0 x w)]; exact hQyle x w)
          have htaily : ∀ x T, 0 < T → ∫ w, max (M.Qy y x w - T) 0 ∂(stdW d') ≤
              ∫ w, max (M.Qx x w - T) 0 ∂(stdW d') := by
            intro x T _
            refine integral_mono ((hinty x).sub (integrable_const T)).pos_part
              ((hA2Qx x).sub (integrable_const T)).pos_part fun w => ?_
            exact max_le_max (by linarith [hQyle x w]) le_rfl
          unfold EQy EQ
          exact ⟨key (fun x w => M.Qy y x w) hQym hQy0 hinty htaily,
            key M.Qx hQxm hQx0 hA2Qx (fun _ _ _ => le_rfl)⟩
