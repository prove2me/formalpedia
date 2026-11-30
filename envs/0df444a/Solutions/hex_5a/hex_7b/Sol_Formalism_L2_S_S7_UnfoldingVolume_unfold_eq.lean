-- Prove2me | solution 1 for Formalism.L2.S.S7.UnfoldingVolume.unfold_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:27:39.095862+00:00
-- url     : https://prove2.me/submissions/53767828-70b6-4b3d-ae9d-4e56df96aa71

import Mathlib
import Definitions.hex_48.hex_0f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GaugeVolumeBound
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrgCountableField
import Definitions.hex_03.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FundamentalDomainTransfer_IsFundamentalDomainOfIsFundDom
import Definitions.hex_e1.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionD
import Definitions.hex_5d.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_DensRat
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_c7.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_UnfoldingVolume
import Theorems.hex_2e.hex_85.Thm_Formalism_L2_S_S7_UnfoldingVolume_Ky_meas
import Theorems.hex_5f.hex_54.Thm_Formalism_L2_S_S7_UnfoldingVolume_Ky_measure
import Theorems.hex_55.hex_31.Thm_Formalism_L2_S_S7_UnfoldingVolume_muA_eq
import Theorems.hex_74.hex_2a.Thm_Formalism_L2_S_S7_UnfoldingVolume_fd_isFund
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_0c.hex_86.Thm_Formalism_L2_SG_PoincareInHH_Cut_isFundamentalDomain_of_isFundDom
import Theorems.hex_e9.hex_80.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_left
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates Formalism.MainNotions.FundamentalDomainUnfolding
open scoped ENNReal Pointwise Classical
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.UnfoldingVolume
variable (I : AutInst)
namespace Formalism.L2.S.S7.UnfoldingVolume
theorem _root_.solution (μf : Measure I.Gf) [μf.IsHaarMeasure] [SigmaFinite μf] (fund : Set I.GA)
    (hfund : I.IsFundDom (I.muA μf) fund) (ys : Finset I.Gf) (hys : ClassReps I ys) (D : I.Gf → Set I.Ginf)
    (hD : ∀ y ∈ ys, IsFundInf I y (muInf I) (D y)) :
    I.muA μf fund = μf I.Kset * ∑ y ∈ ys, muInf I (D y) := by
  have hL : (I.muA μf).IsMulLeftInvariant := rr_muA_left I μf
  haveI : SMulInvariantMeasure (rr_GF I) I.GA (I.muA μf) :=
    ⟨fun c s _ => measure_preimage_mul (I.muA μf) (c : I.GA) s⟩
  have h1 := Formalism.L2.SG.PoincareInHH.Cut.isFundamentalDomain_of_isFundDom I (I.muA μf) fund hfund
  have h2 := fd_isFund I μf ys hys D hD
  rw [h1.measure_eq h2, FD, measure_biUnion_finset]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [muA_eq, Measure.prod_prod, Ky_measure, mul_comm]
  · intro y hy y' hy' hne
    refine Set.disjoint_left.2 fun p hp hp' => hne ?_
    have hk : y⁻¹ * p.2 ∈ I.Kset := hp.2
    have hk' : y'⁻¹ * p.2 ∈ I.Kset := hp'.2
    refine hys.2 y hy y' hy' ⟨1, rrg_one_mem I, (y⁻¹ * p.2) * (y'⁻¹ * p.2)⁻¹, kmul I hk (kinv I hk'), ?_⟩
    show y' = 1 * y * ((y⁻¹ * p.2) * (y'⁻¹ * p.2)⁻¹)
    group
  · intro y hy
    exact (hD y hy).1.prod (Ky_meas I y)
end Formalism.L2.S.S7.UnfoldingVolume
