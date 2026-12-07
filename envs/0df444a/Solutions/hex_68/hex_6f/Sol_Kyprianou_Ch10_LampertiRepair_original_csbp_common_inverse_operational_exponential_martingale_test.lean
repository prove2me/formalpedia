-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.original_csbp_common_inverse_operational_exponential_martingale_test
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:51:41.187488+00:00
-- url     : https://prove2.me/submissions/3bc156fe-4e21-423f-be76-a27334442993

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IsLUB
import Mathlib.Probability.Martingale.Basic
import Theorems.hex_e1.hex_60.Thm_Kyprianou_Ch10_LampertiRepair_actual_csbp_common_inverse_clock_unbounded_stopped_compensated_identity
import Theorems.hex_21.hex_3e.Thm_Kyprianou_Ch10_LampertiRepair_original_csbp_has_no_negative_physical_jumps
import Theorems.hex_b1.hex_8f.Thm_Kyprianou_Ch10_LampertiRepair_original_csbp_cannot_jump_away_from_zero_left_limit
import Theorems.hex_60.hex_7e.Thm_Kyprianou_Ch10_LampertiRepair_first_actual_population_endpoint_has_contact
import Theorems.hex_34.hex_fe.Thm_Kyprianou_Ch10_LampertiRepair_positive_finite_population_before_endpoints_has_compact_band
import Theorems.hex_a1.hex_3c.Thm_Kyprianou_Ch10_LampertiRepair_reverse_exponential_test_normal_form_at_infinite_physical_endpoint
import Theorems.hex_ef.hex_9c.Thm_Kyprianou_Ch10_LampertiRepair_actual_physical_exponential_compensator_integrable_at_finite_total_occupation
import Theorems.hex_cf.hex_fa.Thm_Kyprianou_Ch10_LampertiRepair_reverse_exponential_test_normal_form_at_finite_population_endpoint
import Theorems.hex_29.hex_f2.Thm_Kyprianou_Ch10_LampertiRepair_population_absorption_for_source
import Theorems.hex_43.hex_d9.Thm_Kyprianou_Ch10_Grey_joint_population_version

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem solution
    {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hY : HasCadlagPaths Y)
    (T : Mechanism.Parameters) (hID : HasIdentifiedMechanism Y T)
    (x : Time) :
    ∃ (F : Filtration Time m) (θ : Mass → Ω → Mass)
      (hθ : ∀ a, IsStoppingTime F.rightCont (θ a)),
      (∀ a, F a = naturalPast Y a) ∧
      (∀ᵐ w ∂Y.law x, ∀ a, θ a w = Clock.inverse (Clock.occupation Y.process w) a) ∧
      (∀ w, Monotone (fun a => θ a w)) ∧
      ∀ q : Time, 0 < q → ∀ a b : Time, a ≤ b → ∀ A : Set Ω, MeasurableSet[(hθ (a : Mass)).measurableSpace] A →
        let e (w : Ω) := sInf {t : Mass | t ≠ ⊤ ∧ (Y.process t.toNNReal w = 0 ∨ Y.process t.toNNReal w = ⊤)}
        let L (w : Ω) := if e w = ⊤ then Progeny.total Y.process w
          else Clock.occupation Y.process w (e w).toNNReal
        let U (s : Mass) (w : Ω) := if θ s w = ⊤ then 0 else Y.process (θ s w).toNNReal w
        let S (v : Time) (w : Ω) := (expNegMass q (U v w)).toReal -
          Mechanism.psi T q * ∫ s in Ioc (0 : ℝ) (min (v : Mass) (L w)).toReal,
            (expNegMass q (U (ENNReal.ofReal s) w)).toReal
        (∫ w in A, S a w ∂Y.law x) = ∫ w in A, S b w ∂Y.law x := by
  obtain ⟨F,θ,hθ,hF,hθEq,hθmono,hTests⟩ :=
    Kyprianou.Ch10.LampertiRepair.actual_csbp_common_inverse_clock_unbounded_stopped_compensated_identity Y hB hM hY T hID x
  refine ⟨F,θ,hθ,hF,hθEq,hθmono,?_⟩
  intro q hq
  obtain ⟨R,hRaw,hPast⟩ := hTests q hq
  let e (w : Ω) := sInf {t : Mass | t ≠ ⊤ ∧ (Y.process t.toNNReal w = 0 ∨ Y.process t.toNNReal w = ⊤)}
  let L (w : Ω) := if e w = ⊤ then Progeny.total Y.process w
    else Clock.occupation Y.process w (e w).toNNReal
  let U (s : Mass) (w : Ω) := if θ s w = ⊤ then 0 else Y.process (θ s w).toNNReal w
  let S (v : Time) (w : Ω) := (expNegMass q (U v w)).toReal -
    Mechanism.psi T q * ∫ s in Ioc (0 : ℝ) (min (v : Mass) (L w)).toReal,
      (expNegMass q (U (ENNReal.ofReal s) w)).toReal
  have hC : StageDPathwise.HasAlmostSureCadlag Y :=
    ⟨fun z => (hY z).mono (fun _ hw => hw.1),fun z => (hY z).mono (fun _ hw => hw.2)⟩
  have hAbs := Kyprianou.Ch10.LampertiRepair.population_absorption_for_source Y hB hM hC T hID x
  have hDown := Kyprianou.Ch10.LampertiRepair.original_csbp_has_no_negative_physical_jumps Y hM hY T hID x
  have hZ := Kyprianou.Ch10.LampertiRepair.original_csbp_cannot_jump_away_from_zero_left_limit Y hB hM hY T hID x
  obtain ⟨H,hH,hHExact⟩ := Kyprianou.Ch10.Grey.joint_population_version Y hY
  have hExact : ∀ᵐ w ∂Y.law x, ∀ v : Time, R v w = S v w := by
    filter_upwards [hθEq,hRaw,hY x,hAbs,hDown,hZ,hHExact x] with w hθw hR hw hA hD hZero hH'
    intro v
    have hMeas : Measurable (fun t : Time => Y.process t w) := by
      have H' := hH.comp (measurable_id.prodMk (measurable_const (a := w)))
      convert H' using 1
      funext t
      exact (hH' t).symm
    obtain ⟨hBefore,hEnd⟩ := Kyprianou.Ch10.LampertiRepair.first_actual_population_endpoint_has_contact (fun t => Y.process t w) hw.1
    have hBand (t : Time) (ht : (t : Mass) < e w) :
        ∃ d D : Time, 0 < d ∧ d ≤ D ∧ ∀ s ≤ t, (d : Mass) ≤ Y.process s w ∧ Y.process s w ≤ (D : Mass) := by
      obtain ⟨d,D,hd,hBounds⟩ := Kyprianou.Ch10.LampertiRepair.positive_finite_population_before_endpoints_has_compact_band (fun t => Y.process t w) t
        (fun s hs => hBefore s ((ENNReal.coe_le_coe.mpr hs.2).trans_lt ht)) hw.1 hw.2 hD hZero
      have h0 := hBounds 0 ⟨le_rfl,zero_le⟩
      exact ⟨d,D,hd,(ENNReal.coe_le_coe.mp (h0.1.trans h0.2).le),
        fun s hs => ⟨(hBounds s ⟨zero_le,hs⟩).1.le,(hBounds s ⟨zero_le,hs⟩).2.le⟩⟩
    rw [hR v]
    dsimp only [S,U,L]
    simp only [hθw]
    by_cases h : e w = ⊤
    · simp only [h,if_pos]
      exact Kyprianou.Ch10.LampertiRepair.reverse_exponential_test_normal_form_at_infinite_physical_endpoint
        Y.process w hMeas (fun t => hBand t (h.symm ▸ ENNReal.coe_lt_top)) q v hq (Mechanism.psi T q)
        (fun hFin => Kyprianou.Ch10.LampertiRepair.actual_physical_exponential_compensator_integrable_at_finite_total_occupation
          (fun t => Y.process t w) hMeas q (Mechanism.psi T q) hFin)
    · simp only [h,if_false]
      let b := (e w).toNNReal
      have he : (b : Mass) = e w := ENNReal.coe_toNNReal h
      have HEnd := hEnd b he.symm
      have HAbs (t : Time) (ht : b ≤ t) : Y.process t w = Y.process b w := by
        rcases HEnd with h0 | hi
        · exact ((hA b t ht).1 h0).trans h0.symm
        · exact ((hA b t ht).2 hi).trans hi.symm
      exact Kyprianou.Ch10.LampertiRepair.reverse_exponential_test_normal_form_at_finite_population_endpoint Y.process w b hMeas HEnd HAbs
        (fun s hs => hBand s (he ▸ ENNReal.coe_lt_coe.mpr hs)) q v hq (Mechanism.psi T q)
  intro a b hab A hA
  change (∫ w in A, S a w ∂Y.law x) = ∫ w in A, S b w ∂Y.law x
  have ha := integral_congr_ae (ae_restrict_of_ae (hExact.mono (fun _ hw => hw a)) :
    R a =ᵐ[(Y.law x).restrict A] S a)
  have hb := integral_congr_ae (ae_restrict_of_ae (hExact.mono (fun _ hw => hw b)) :
    R b =ᵐ[(Y.law x).restrict A] S b)
  exact (ha.symm.trans (hPast a b hab A hA)).trans hb
