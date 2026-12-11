-- Prove2me | solution 1 for Mata2024.Bridges.switchBarrierShiftAbove
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:12:14.147646+00:00
-- url     : https://prove2.me/submissions/69636feb-5259-484c-9ec0-41630fabbe9f

import Theorems.hex_ab.hex_3b.Thm_Mata2024_Bridges_switchEpochBracket
import Theorems.hex_46.hex_b8.Thm_Mata2024_Bridges_switchBarrierInitialUpper
import Theorems.hex_63.hex_ec.Thm_Noba2021_Bridges_initialAtomPolicyShift
import Theorems.hex_3a.hex_40.Thm_Noba2021_Bridges_initialRegulatorAtom
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) (b : E → ℝ) (hb : Barriers S b)
    (x y : ℝ) (hy : b i ≤ y) (hyx : y ≤ x) (π : Policy Ω) (hπ : IsSwitchBarrier S i b y π) :
    let ρ : Policy Ω := ⟨fun t ω => π.L t ω+(x-y),π.R⟩
    IsSwitchBarrier S i b x ρ ∧
      switchNPV S i ρ.L = switchNPV S i π.L + ENNReal.ofReal (x-y) := by
  classical
  dsimp only
  let δ := x-y
  let ρ : Policy Ω := ⟨fun t ω => π.L t ω+δ,π.R⟩
  change IsSwitchBarrier S i b x ρ ∧ switchNPV S i ρ.L = switchNPV S i π.L + ENNReal.ofReal δ
  have hd : 0 ≤ δ := sub_nonneg.mpr hyx
  have hQ (t : ℝ≥0) (ω : Ω) : switchReserve S x ρ t ω = switchReserve S y π t ω := by
    unfold switchReserve ρ δ
    ring
  have hPolicy : IsPolicy (P:=S.Pmap i) (F:=S.Fmap i) ρ := by
    refine ⟨fun t => (hπ.1.1 t).add measurable_const,hπ.1.2.1,?_⟩
    filter_upwards [hπ.1.2.2] with ω ho
    exact ⟨ho.1.add_const _,ho.2.1,add_nonneg ho.2.2.1 hd,ho.2.2.2.1,
      fun t => (ho.2.2.2.2.1 t).add continuousWithinAt_const,ho.2.2.2.2.2⟩
  have hPath := Mata2024.Bridges.switchBarrierInitialUpper S hS i b hb y hy π hπ
  have hMeasure : ∀ᵐ ω ∂S.Pmap i,
      pathMeasure (fun t => ρ.L t ω) =
        pathMeasure (fun t => π.L t ω) + ENNReal.ofReal δ • Measure.dirac (0:ℝ) := by
    filter_upwards [hπ.1.2.2] with ω ho
    exact Noba2021.Bridges.initialAtomPolicyShift _ ho.1 ho.2.2.1 ho.2.2.2.2.1 δ hd
  refine ⟨⟨hPolicy,?_⟩,?_⟩
  · filter_upwards [hπ.2,hπ.1.2.2,hPath,hMeasure,Mata2024.Bridges.switchEpochBracket S hS i]
      with ω hBand hPol hIni hL hEpoch
    simp_rw [hQ]
    rw [hL]
    have hAt : (0:ℝ) ∈ {t : ℝ | 0 ≤ t ∧ switchReserve S y π t.toNNReal ω = b (S.H t.toNNReal ω)} := by
      exact ⟨le_rfl,by rw [Real.toNNReal_zero,hIni.1,hEpoch.2.2.1]⟩
    have hAtom : pathMeasure (fun t => π.R t ω) {0} = 0 := by
      rw [Noba2021.Bridges.initialRegulatorAtom _ hPol.2.1 hPol.2.2.2.1 hPol.2.2.2.2.2,hIni.2,ENNReal.ofReal_zero]
    have hSing : (ENNReal.ofReal δ • Measure.dirac (0:ℝ)) ⟂ₘ pathMeasure (fun t => π.R t ω) := by
      refine ⟨({0}:Set ℝ)ᶜ,measurableSet_singleton _ |>.compl,?_,by simpa only [compl_compl] using hAtom⟩
      simp
    refine ⟨hBand.1,?_,hBand.2.2.1,hBand.2.2.2.add_left hSing⟩
    rw [Measure.add_apply,Measure.smul_apply,smul_eq_mul,hBand.2.1,Measure.dirac_apply,
      Set.indicator_of_notMem (by exact fun h => h hAt),mul_zero,zero_add]
  · letI : IsProbabilityMeasure (S.Pmap i) := (hS.2.2.1 i).2.1
    unfold switchNPV
    have H : ∀ᵐ ω ∂S.Pmap i, (∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω) ∂pathMeasure (fun u => ρ.L u ω)) =
        (∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω) ∂pathMeasure (fun u => π.L u ω)) + ENNReal.ofReal δ := by
      filter_upwards [hMeasure] with ω h
      rw [h,lintegral_add_measure,lintegral_smul_measure,smul_eq_mul,lintegral_dirac]
      simp [discount]
    rw [lintegral_congr_ae H,lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
