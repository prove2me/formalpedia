-- Prove2me | solution 1 for DeepMDP.bisimulation_metric_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:08:19.165668+00:00
-- url     : https://prove2.me/submissions/b5fdbcbd-29e4-4818-8674-6b5fb7bdff14

import Mathlib
import Definitions.hex_f5.hex_88.Def_DeepMDP_Basic

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace DeepMDP

theorem _root_.solution {Sb A : Type*} [MetricSpace Sb] [MeasurableSpace Sb]
    [BorelSpace Sb] [SecondCountableTopology Sb] [CompleteSpace Sb]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (Rb : Sb → A → ℝ) (Pb : A → Kernel Sb Sb) (γ : ℝ) (hMb : IsMDP Rb Pb γ)
    (KRb KPb : ℝ≥0) (hLip : IsLipschitzMDP Rb Pb KRb KPb) (hA1 : γ * (KPb : ℝ) < 1) (x y : Sb) :
    bisimMetric Rb (fun x a => Pb a x) γ x y ≤
      ENNReal.ofReal ((1 - γ) * KRb / (1 - γ * KPb)) * edist x y := by
  have hγ0 : 0 ≤ γ := hMb.1.1
  have hγ1 : γ < 1 := hMb.1.2
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1.le
  have h_denom_pos : 0 < 1 - γ * (KPb : ℝ) := sub_pos.mpr hA1
  have h_denom_ne : 1 - γ * (KPb : ℝ) ≠ 0 := h_denom_pos.ne'
  set K_real : ℝ := (1 - γ) * (KRb : ℝ) / (1 - γ * (KPb : ℝ))
  have hK_nonneg : 0 ≤ K_real :=
    div_nonneg (mul_nonneg h1γ (NNReal.coe_nonneg _)) h_denom_pos.le
  have hK_eq : (1 - γ) * (KRb : ℝ) + γ * K_real * (KPb : ℝ) = K_real := by
    have h1 : K_real * (1 - γ * (KPb : ℝ)) = (1 - γ) * (KRb : ℝ) :=
      div_mul_cancel₀ _ h_denom_ne
    rw [← h1]
    ring
  set K : ℝ≥0∞ := ENNReal.ofReal K_real
  have hK_top : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have h_coupling (a : A) (u v : Sb) :
      IsCoupling (Pb a u) (Pb a v) ((Pb a u).prod (Pb a v)) := by
    have : IsMarkovKernel (Pb a) := hMb.2.1 a
    exact ⟨Measure.fst_prod, Measure.snd_prod⟩
  have h_iter : ∀ (n : ℕ) (u v : Sb),
      bisimIter Rb (fun x a => Pb a x) γ n u v ≤ K * edist u v := by
    intro n
    induction n with
    | zero =>
      intro u v
      exact bot_le
    | succ n ih =>
      intro u v
      refine iSup_le fun a => ?_
      have h_int (c : Measure (Sb × Sb)) (hc : IsCoupling (Pb a u) (Pb a v) c) :
          transportCost (bisimIter Rb (fun x a => Pb a x) γ n) (Pb a u) (Pb a v) ≤
            K * ∫⁻ z, edist z.1 z.2 ∂c := by
        have h_le :
            transportCost (bisimIter Rb (fun x a => Pb a x) γ n) (Pb a u) (Pb a v) ≤
              ∫⁻ z, bisimIter Rb (fun x a => Pb a x) γ n z.1 z.2 ∂c :=
          iInf₂_le c hc
        refine h_le.trans ?_
        calc ∫⁻ z, bisimIter Rb (fun x a => Pb a x) γ n z.1 z.2 ∂c
          _ ≤ ∫⁻ z, K * edist z.1 z.2 ∂c := lintegral_mono fun z => ih z.1 z.2
          _ = K * ∫⁻ z, edist z.1 z.2 ∂c := lintegral_const_mul' K _ hK_top
      have h_tc :
          transportCost (bisimIter Rb (fun x a => Pb a x) γ n) (Pb a u) (Pb a v) ≤
            K * wasserstein (Pb a u) (Pb a v) := by
        rcases eq_or_ne K 0 with hK0 | hK0
        · refine (h_int ((Pb a u).prod (Pb a v)) (h_coupling a u v)).trans ?_
          simp [hK0]
        · have h_inv :
              K⁻¹ * transportCost (bisimIter Rb (fun x a => Pb a x) γ n) (Pb a u) (Pb a v) ≤
                wasserstein (Pb a u) (Pb a v) := by
            refine le_iInf₂ fun c hc => ?_
            calc K⁻¹ * transportCost (bisimIter Rb (fun x a => Pb a x) γ n) (Pb a u) (Pb a v)
              _ ≤ K⁻¹ * (K * ∫⁻ z, edist z.1 z.2 ∂c) := mul_le_mul_right (h_int c hc) K⁻¹
              _ = (K⁻¹ * K) * ∫⁻ z, edist z.1 z.2 ∂c := (mul_assoc _ _ _).symm
              _ = ∫⁻ z, edist z.1 z.2 ∂c := by rw [ENNReal.inv_mul_cancel hK0 hK_top, one_mul]
          calc transportCost (bisimIter Rb (fun x a => Pb a x) γ n) (Pb a u) (Pb a v)
            _ = (K * K⁻¹) *
                  transportCost (bisimIter Rb (fun x a => Pb a x) γ n) (Pb a u) (Pb a v) := by
              rw [ENNReal.mul_inv_cancel hK0 hK_top, one_mul]
            _ = K * (K⁻¹ *
                  transportCost (bisimIter Rb (fun x a => Pb a x) γ n) (Pb a u) (Pb a v)) :=
              mul_assoc _ _ _
            _ ≤ K * wasserstein (Pb a u) (Pb a v) := mul_le_mul_right h_inv K
      have h_rew :
          ENNReal.ofReal ((1 - γ) * |Rb u a - Rb v a|) ≤
            ENNReal.ofReal ((1 - γ) * (KRb : ℝ)) * edist u v := by
        calc ENNReal.ofReal ((1 - γ) * |Rb u a - Rb v a|)
          _ = ENNReal.ofReal (1 - γ) * ENNReal.ofReal |Rb u a - Rb v a| :=
            ENNReal.ofReal_mul h1γ
          _ = ENNReal.ofReal (1 - γ) * edist (Rb u a) (Rb v a) := by
            rw [← Real.dist_eq, ← edist_dist]
          _ ≤ ENNReal.ofReal (1 - γ) * ((KRb : ℝ≥0∞) * edist u v) :=
            mul_le_mul_right ((hLip a).1 u v) _
          _ = (ENNReal.ofReal (1 - γ) * ENNReal.ofReal (KRb : ℝ)) * edist u v := by
            rw [ENNReal.ofReal_coe_nnreal, mul_assoc]
          _ = ENNReal.ofReal ((1 - γ) * (KRb : ℝ)) * edist u v := by
            rw [← ENNReal.ofReal_mul h1γ]
      have h_trans :
          ENNReal.ofReal γ *
              transportCost (bisimIter Rb (fun x a => Pb a x) γ n) (Pb a u) (Pb a v) ≤
            ENNReal.ofReal (γ * K_real * (KPb : ℝ)) * edist u v := by
        calc ENNReal.ofReal γ *
              transportCost (bisimIter Rb (fun x a => Pb a x) γ n) (Pb a u) (Pb a v)
          _ ≤ ENNReal.ofReal γ * (K * wasserstein (Pb a u) (Pb a v)) :=
            mul_le_mul_right h_tc _
          _ ≤ ENNReal.ofReal γ * (K * ((KPb : ℝ≥0∞) * edist u v)) :=
            mul_le_mul_right (mul_le_mul_right ((hLip a).2 u v) _) _
          _ = (ENNReal.ofReal γ * K * ENNReal.ofReal (KPb : ℝ)) * edist u v := by
            rw [ENNReal.ofReal_coe_nnreal, mul_assoc, mul_assoc]
          _ = ENNReal.ofReal (γ * K_real * (KPb : ℝ)) * edist u v := by
            rw [← ENNReal.ofReal_mul hγ0, ← ENNReal.ofReal_mul (mul_nonneg hγ0 hK_nonneg)]
      calc ENNReal.ofReal ((1 - γ) * |Rb u a - Rb v a|) +
            ENNReal.ofReal γ *
              transportCost (bisimIter Rb (fun x a => Pb a x) γ n) (Pb a u) (Pb a v)
        _ ≤ ENNReal.ofReal ((1 - γ) * (KRb : ℝ)) * edist u v +
              ENNReal.ofReal (γ * K_real * (KPb : ℝ)) * edist u v :=
          add_le_add h_rew h_trans
        _ = (ENNReal.ofReal ((1 - γ) * (KRb : ℝ)) +
              ENNReal.ofReal (γ * K_real * (KPb : ℝ))) * edist u v :=
          (add_mul _ _ _).symm
        _ = ENNReal.ofReal ((1 - γ) * (KRb : ℝ) + γ * K_real * (KPb : ℝ)) * edist u v := by
          rw [← ENNReal.ofReal_add (mul_nonneg h1γ (NNReal.coe_nonneg _))
            (mul_nonneg (mul_nonneg hγ0 hK_nonneg) (NNReal.coe_nonneg _))]
        _ = K * edist u v := by
          rw [hK_eq]
  exact iSup_le fun n => h_iter n x y

end DeepMDP
