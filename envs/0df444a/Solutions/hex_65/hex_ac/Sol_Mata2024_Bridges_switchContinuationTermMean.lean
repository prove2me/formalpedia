-- Prove2me | solution 1 for Mata2024.Bridges.switchContinuationTermMean
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:56:51.379746+00:00
-- url     : https://prove2.me/submissions/ba67dbbf-88b5-4ebf-9fac-dc25fb572290

import Theorems.hex_3f.hex_54.Thm_Mata2024_Bridges_singleBarrierContinuationMean
import Theorems.hex_4a.hex_a0.Thm_Mata2024_Bridges_switchBarrierNegativeAffine
import Theorems.hex_67.hex_dd.Thm_Mata2024_Bridges_switchBarrierValueMeasurable
import Theorems.hex_7b.hex_b2.Thm_Mata2024_Bridges_finiteDiscountCashToReal
import Theorems.hex_d7.hex_39.Thm_Mata2024_map_reflection
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β)
    (b : E → ℝ) (hb : Barriers S b) (i j : E) (hij : i ≠ j) (x : ℝ)
    (B : ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ) (hmB : Measurable B)
    (hB : ∀ (u : ℝ) (Y : ℝ≥0→ℝ), Y 0 = 0 → IsCadlag Y →
        (0 < b i ∨ b i = 0 ∧ LocallyBoundedVariationOn Y univ) → ∀ T > (0:ℝ≥0),
        let y (s : ℝ) := if s < 0 then 0 else u+Y s.toNNReal
        let l (s : ℝ≥0) := if 0 < b i then Lst y (b i) (s : ℝ)
          else (variationOnFromTo Y univ 0 s+Y s)/2+max u 0
        let r (s : ℝ≥0) := if 0 < b i then Rst y (b i) (s : ℝ)
          else (variationOnFromTo Y univ 0 s-Y s)/2+max (-u) 0
        B (T,u,Y) = u+Y T-leftLim (fun s : ℝ => l s.toNNReal) (T:ℝ)+leftLim (fun s : ℝ => r s.toNNReal) (T:ℝ))
    (hmL : Measurable (fun u => switchNPV S j (switchBarrier S j b u).L))
    (hmR : Measurable (fun u => switchNPV S j (switchBarrier S j b u).R)) :
    let Tlaw := (expMeasure (exitRate S i)).map Real.toNNReal
    let Dlaw := (S.Psingle i).map (fun ω t => (S.single i).X t ω)
    let p := S.rate i j / exitRate S i
    let μ := (ENNReal.ofReal p • Tlaw).prod (Dlaw.prod (S.jumpLaw i j))
    let w (a : ℝ≥0×(ℝ≥0→ℝ)×ℝ) := ENNReal.ofReal (Real.exp (-S.q i*(a.1:ℝ)))
    let y (a : ℝ≥0×(ℝ≥0→ℝ)×ℝ) := B (a.1,x,a.2.1)+a.2.2
    let ℓ := ∫⁻ a,w a*switchNPV S j (switchBarrier S j b (y a)).L ∂μ
    let ρ := ∫⁻ a,w a*switchNPV S j (switchBarrier S j b (y a)).R ∂μ
    let H (u : ℝ) := ∫ z,affineExtend β (Vb S β b) (u+z) j ∂S.jumpLaw i j
    let U (t : ℝ) (ω : Ω) := Real.exp (-(S.q i+exitRate S i)*t) *
      H (reserve (S.single i) x (barrier (S.single i) (b i) x) t.toNNReal ω)
    ℓ < ⊤ → ρ < ⊤ →
      (ℓ.toReal-β*ρ.toReal = p*exitRate S i *
        fullOccupation (S.single i) (S.q i+exitRate S i) x (barrier (S.single i) (b i) x) H) ∧
      (p ≠ 0 → (∀ᵐ ω ∂S.Psingle i, IntegrableOn (fun t => U t ω) (Ici (0:ℝ))) ∧
        Integrable (fun ω => ∫ t in Ici (0:ℝ),U t ω) (S.Psingle i)) := by
  dsimp only
  intro hL hR
  let Tlaw := (expMeasure (exitRate S i)).map Real.toNNReal
  let Dlaw := (S.Psingle i).map (fun ω t => (S.single i).X t ω)
  let p := S.rate i j / exitRate S i
  let C := ℝ≥0×(ℝ≥0→ℝ)×ℝ
  let ν := Tlaw.prod (Dlaw.prod (S.jumpLaw i j))
  let μ := (ENNReal.ofReal p • Tlaw).prod (Dlaw.prod (S.jumpLaw i j))
  let w (a : C) := Real.exp (-S.q i*(a.1:ℝ))
  let y (a : C) := B (a.1,x,a.2.1)+a.2.2
  let L (a : C) := switchNPV S j (switchBarrier S j b (y a)).L
  let R (a : C) := switchNPV S j (switchBarrier S j b (y a)).R
  let v (u : ℝ) := affineExtend β (Vb S β b) u j
  have he (u : ℝ) : v u = Vb S β b u j := by
    by_cases h : u ≤ 0
    · simpa only [v,affineExtend,if_pos h] using
        (Mata2024.Bridges.switchBarrierNegativeAffine S hS β hβ b hb j u h).symm
    · exact if_neg h
  have hmV : Measurable v := by
    rw [show v = fun u => Vb S β b u j from funext he]
    exact (Mata2024.Bridges.switchBarrierValueMeasurable S hS β hβ b hb j).continuous.measurable
  have hmW : Measurable w := Real.continuous_exp.measurable.comp
    (measurable_const.mul (measurable_coe_nnreal_real.comp measurable_fst))
  have hmY : Measurable y := (hmB.comp (measurable_fst.prodMk
    (measurable_const.prodMk (measurable_fst.comp measurable_snd)))).add (measurable_snd.comp measurable_snd)
  have heq (a : C) : (L a).toReal-β*(R a).toReal = v (y a) := by
    rw [he]
    have H := Mata2024.map_reflection S hS β hβ b hb (y a) j
    unfold Vb switchValue
    rw [← EReal.coe_ennreal_toReal H.2.2.1.ne,← EReal.coe_ennreal_toReal H.2.1.2.2.ne,
      ← EReal.coe_mul,← EReal.coe_sub,EReal.toReal_coe]
  have hr : 0 < exitRate S i := (hS.1.2.2.1 i).2.2.2.1
  have hp : 0 ≤ p := div_nonneg (((hS.1.2.2.1 i).2.2.2.2 j hij).1) hr.le
  letI : IsProbabilityMeasure (S.Psingle i) := (hS.1.2.2.1 i).1
  letI : IsProbabilityMeasure (S.jumpLaw i j) := ((hS.1.2.2.1 i).2.2.2.2 j hij).2
  have hmX : Measurable (fun ω t => (S.single i).X t ω) :=
    measurable_pi_lambda _ (fun t => ((S.single i).adapted t).mono ((S.Fsingle i).le t) le_rfl)
  letI : IsProbabilityMeasure Dlaw := Measure.isProbabilityMeasure_map hmX.aemeasurable
  have hμ : μ = ENNReal.ofReal p • ν := Measure.prod_smul_left (ENNReal.ofReal p)
  have hI := Mata2024.Bridges.finiteDiscountCashToReal μ w hmW (fun _ => Real.exp_nonneg _) L R
    (hmL.comp hmY) (hmR.comp hmY) hL hR β
  simp_rw [heq] at hI
  change
    (((∫⁻ a,ENNReal.ofReal (w a)*L a ∂μ).toReal-β*(∫⁻ a,ENNReal.ofReal (w a)*R a ∂μ).toReal =
      p*exitRate S i * fullOccupation (S.single i) (S.q i+exitRate S i) x
        (barrier (S.single i) (b i) x) (fun u => ∫ z,v (u+z) ∂S.jumpLaw i j))) ∧ _
  constructor
  · by_cases hp0 : p = 0
    · rw [hI.2,hμ,hp0,ENNReal.ofReal_zero,zero_smul,integral_zero_measure,zero_mul,zero_mul]
    · have hInt : Integrable (fun a => w a*v (y a)) ν := by
        have h := hI.1
        rw [hμ] at h
        exact (integrable_smul_measure
          (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne hp (Ne.symm hp0))).ne' ENNReal.ofReal_ne_top).mp h
      letI : IsProbabilityMeasure (S.Psingle i) := (hS.1.2.2.1 i).1
      letI : IsProbabilityMeasure (S.jumpLaw i j) := ((hS.1.2.2.1 i).2.2.2.2 j hij).2
      have H := Mata2024.Bridges.singleBarrierContinuationMean (S.Psingle i) (S.Fsingle i) (S.single i)
        (b i) x (S.q i) (exitRate S i) (hb i) hr (S.jumpLaw i j) v hmV B hmB hB hInt
      change _ = p*exitRate S i * _
      rw [hI.2,hμ,integral_smul_measure,ENNReal.toReal_ofReal hp]
      change p*(∫ a,w a*v (y a) ∂ν) = _
      rw [H.1]
      ring
  · intro hn
    have hInt : Integrable (fun a => w a*v (y a)) ν := by
      have h := hI.1
      rw [hμ] at h
      exact (integrable_smul_measure
        (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne hp hn.symm)).ne' ENNReal.ofReal_ne_top).mp h
    letI : IsProbabilityMeasure (S.Psingle i) := (hS.1.2.2.1 i).1
    letI : IsProbabilityMeasure (S.jumpLaw i j) := ((hS.1.2.2.1 i).2.2.2.2 j hij).2
    exact (Mata2024.Bridges.singleBarrierContinuationMean (S.Psingle i) (S.Fsingle i) (S.single i)
      (b i) x (S.q i) (exitRate S i) (hb i) hr (S.jumpLaw i j) v hmV B hmB hB hInt).2
