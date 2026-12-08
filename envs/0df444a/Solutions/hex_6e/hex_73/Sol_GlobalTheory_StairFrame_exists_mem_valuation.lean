-- Prove2me | solution 1 for GlobalTheory.StairFrame.exists_mem_valuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T06:40:52.908358+00:00
-- url     : https://prove2.me/submissions/5b9a5d15-799e-467a-8e65-d16077449994

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_a1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceHermitianFrameProperties
import Definitions.hex_d4.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSplitPointFrameCharacter
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_1f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedCharacterDetLatticeStabilizerEqOne
import Definitions.hex_af.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousSingleAt
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
import Definitions.hex_8f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorDecompositionEqZero
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson
import Definitions.hex_9a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSplitPointBesselStaircaseLatticeFrame
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_2b.hex_dd.Thm_Formalism_L2_Th1_D_Pair_exp_log
import Theorems.hex_23.hex_78.Thm_Formalism_L2_Th1_F_EvenThetaIsogeny_count
import Theorems.hex_95.hex_0f.Thm_GlobalTheory_IsAnalyticGroupChart_exp_log
import Theorems.hex_17.hex_ba.Thm_GroundTheory_Global_mem_fractionalIdeal_iff_forall_valuation_le
import Theorems.hex_40.hex_b1.Thm_GroundTheory_Global_valuation_le_of_mem_fractionalIdeal
import Theorems.hex_b7.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_PackingSeparation_count


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.StairFrame
open GlobalTheory.FinPl (SplitPt Frame)
open GlobalTheory.FinPl.FrameLat
variable {D : D7}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : SplitPt D k)
  {w : HeightOneSpectrum (𝓞 D.host.E)}
namespace GlobalTheory.StairFrame
theorem _root_.solution {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))
    {I : FractionalIdeal (𝓞 K)⁰ K} (hI : I ≠ 0) :
    ∃ u ∈ I, w.valuation K u = WithZero.exp (-FractionalIdeal.count K w I) := by
  by_contra hc
  push Not at hc
  have hw : (w.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.2 w.ne_bot
  have hne : (w.asIdeal : FractionalIdeal (𝓞 K)⁰ K) * I ≠ 0 := mul_ne_zero hw hI
  have hle : I ≤ (w.asIdeal : FractionalIdeal (𝓞 K)⁰ K) * I := by
    intro u hu
    refine (GroundTheory.Global.mem_fractionalIdeal_iff_forall_valuation_le (Units.mk0 _ hne) u).2 fun v => ?_
    have h1 := GroundTheory.Global.valuation_le_of_mem_fractionalIdeal v hu
    rw [Units.val_mk0, FractionalIdeal.count_mul _ _ hw hI]
    by_cases hv : w = v
    · subst hv
      rw [FractionalIdeal.count_self]
      rcases eq_or_ne (w.valuation K u) 0 with h0 | h0
      · rw [h0]; exact zero_le
      · have h2 := lt_of_le_of_ne h1 (hc u hu)
        rw [← WithZero.exp_log h0, WithZero.exp_lt_exp] at h2
        rw [← WithZero.exp_log h0, WithZero.exp_le_exp]
        omega
    · rwa [FractionalIdeal.count_maximal_coprime _ _ hv, zero_add]
  have := FractionalIdeal.count_mono K w hI hle
  rw [FractionalIdeal.count_mul _ _ hw hI, FractionalIdeal.count_self] at this
  omega
end GlobalTheory.StairFrame
