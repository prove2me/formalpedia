-- Prove2me | solution 1 for PI.AprimeInfW.DG.eq_zero_of_setIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:03:42.535485+00:00
-- url     : https://prove2.me/submissions/29eb047b-8f52-494a-89cf-bc9f5c4e1858

import Mathlib
import Definitions.hex_a2.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PushSupp
import Definitions.hex_7e.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_EqZeroOfSetIntegral
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW PI.AprimeInfW.DG
open MeasureTheory Topology Set Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {V X Y : Type} [TopologicalSpace V] [MeasurableSpace V] [OpensMeasurableSpace V]
  [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X]
  {μ : Measure V} {f : V → Y} {ι : X → Y} {U : Set V} {ν : Measure X} {B : Set X}
  {fib : X → Measure V}
namespace PI.AprimeInfW.DG
theorem _root_.solution [LocallyCompactSpace X] [ν.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts ν] (D : X → ℝ) (W : Set X) (b0 : X) (hW : W ∈ 𝓝 b0)
    (hD : ContinuousOn D W) (h0 : ∀ S, IsCompact S → S ⊆ W → ∫ b in S, D b ∂ν = 0) :
    D b0 = 0 := by
  have claim : ∀ G : X → ℝ, ContinuousOn G W →
      (∀ S, IsCompact S → S ⊆ W → ∫ b in S, G b ∂ν = 0) → ¬ (0 < G b0) := by
    intro G hG h0G hpos
    have hcont : ContinuousAt G b0 := (hG b0 (mem_of_mem_nhds hW)).continuousAt hW
    have hev : ∀ᶠ b in 𝓝 b0, G b0 / 2 < G b := hcont.eventually (lt_mem_nhds (half_lt_self hpos))
    obtain ⟨K, hK, hKN, hKc⟩ := local_compact_nhds (inter_mem hev hW)
    have hKW : K ⊆ W := hKN.trans inter_subset_right
    have hpos' : 0 < ν K := Measure.measure_pos_of_mem_nhds ν hK
    have hfin : ν K < ⊤ := hKc.measure_lt_top
    have hint : IntegrableOn G K ν := (hG.mono hKW).integrableOn_compact hKc
    have hle : ∫ b in K, G b0 / 2 ∂ν ≤ ∫ b in K, G b ∂ν :=
      setIntegral_mono_on (integrableOn_const hfin.ne) hint hKc.measurableSet
        (fun b hb => (hKN hb).1.le)
    rw [h0G K hKc hKW, setIntegral_const, smul_eq_mul] at hle
    have hr : 0 < ν.real K := by
      rw [Measure.real]
      exact ENNReal.toReal_pos hpos'.ne' hfin.ne
    nlinarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · apply claim (fun b => -D b) hD.neg (fun S hS hSW => by rw [integral_neg, h0 S hS hSW, neg_zero])
    show 0 < -D b0
    linarith
  · exact claim D hD h0 hpos
end PI.AprimeInfW.DG
