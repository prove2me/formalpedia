-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefShiftPolynomial_proof_f6fecc098bd1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:47:38.160215+00:00
-- url     : https://prove2.me/submissions/f36c38c4-6ed1-4c09-abf9-28768fd60d0a

import Mathlib
import Definitions.hex_f5.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefShiftPolynomial
import Definitions.hex_d1.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFujitaGeneric
import Definitions.hex_b0.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartLatQCech
import Definitions.hex_7d.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEulerHilbert
import Definitions.hex_ae.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEventualPolyLine
import Definitions.hex_36.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftDegreePolynomial
import Definitions.hex_e9.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefShiftPolynomial
import Theorems.hex_20.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EventualPolynomial_proof_d71a9f72ffb5
import Theorems.hex_4f.hex_37.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MultigradedHilbertPolynomial_proof_7a4174071d37
import Theorems.hex_6e.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftDegreePolynomial_genericFibre_177d2ef8ca8b
import Theorems.hex_c4.hex_80.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftDegreePolynomial_proof_f1b5a78ce660
import Theorems.hex_07.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_AssociatedMultiHomogPrime_proof_749a219c930b
import Theorems.hex_57.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlockAdjoinPrime_proof_5bce0e875870
import Theorems.hex_f2.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ColonMultiHomog_proof_89514dc80a8c
import Theorems.hex_26.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ConservationOfNumber_proof_6bf074de633c
import Theorems.hex_79.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutByForm_proof_b44260dcf444
import Theorems.hex_54.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutPieces_proof_0d2ae38a67a0
import Theorems.hex_12.hex_16.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTClosure_proof_64088810f424
import Theorems.hex_13.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTEventuallyConst_proof_42eb709a2798
import Theorems.hex_1d.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTOfUnitSteps_proof_41122ca94b7b
import Theorems.hex_f9.hex_17.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DiffStepExpansion_proof_58c438165979
import Theorems.hex_e8.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DimStrictDrop_proof_15777780f510
import Theorems.hex_09.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_EventualValueFacts_proof_11bc4474d04d
import Theorems.hex_11.hex_72.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepHilb_proof_9860939069fd
import Theorems.hex_cb.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepLength_proof_86d6f2aa590e
import Theorems.hex_d5.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericPieceRank_proof_7cb93377162e
import Theorems.hex_ad.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedPieceFree_proof_1de8e556616d
import Theorems.hex_8f.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedPieceQuot_proof_ce5357543371
import Theorems.hex_a3.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbDegBound_proof_217df29a6fd6
import Theorems.hex_79.hex_05.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbFnCut_proof_a651fe2909d2
import Theorems.hex_51.hex_47.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbFnVanishBlock_proof_30f55825ab61
import Theorems.hex_5e.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumAssoc_proof_dc97b3a45d1b
import Theorems.hex_5e.hex_88.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumOfFiltration_proof_3beeaac7352f
import Theorems.hex_a3.hex_99.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumVanish_proof_7f139f099c8c
import Theorems.hex_ca.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MixedDiffLinear_proof_c8fa9d60a210
import Theorems.hex_41.hex_40.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultAtPrimeAtMinimal_proof_af70a5a37a53
import Theorems.hex_62.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultiHomogPrimeCriterion_proof_5052a3ab7930
import Theorems.hex_21.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrimeFiltration_proof_b2d01b14f6ac
import Theorems.hex_c6.hex_16.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_RelevantDimGe_proof_edf5b5ec95d4
import Theorems.hex_94.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialCycleEval_proof_017382fa96cd
import Theorems.hex_23.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialDimBound_proof_548075edbce9
import Theorems.hex_27.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealCorresp_proof_bd738eb41ba7
import Theorems.hex_77.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealMultiHomog_proof_41306882bd1b
import Theorems.hex_79.hex_79.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealSurj_proof_5a2bf0b15861
import Theorems.hex_32.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialMultAt_proof_48501fc8ffc0
import Theorems.hex_70.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialPieceRank_proof_72f9ec9b0a7a
import Theorems.hex_07.hex_32.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_TopDimMinimal_proof_02dfc18e0d04
import Theorems.hex_12.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_GenericFibreDim_proof_78a7cae5f150


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace NefShiftPolynomial
theorem _root_.solution (hF : FujitaGeneric.Statement) (hC : ChartLatQCech.Statement)
    (hE : EulerHilbert.Statement) (hL : EventualPolyLine.Statement) : NefShiftPolynomial.Statement := by
  intro K _ ι _ Ω _ _ y D a _ hV _ hN
  let _ : LinearOrder K := LinearOrder.lift' (Fintype.equivFin K) (Fintype.equivFin K).injective
  let _ : ∀ k, LinearOrder (ι k) := fun k =>
    LinearOrder.lift' (Fintype.equivFin (ι k)) (Fintype.equivFin (ι k)).injective
  obtain ⟨hQ, hdim⟩ := ShiftDegreePolynomial.genericFibre hV
  set Q := (mCoordIdeal y).map (MvPolynomial.map (Int.castRingHom ℚ)) with hQdef
  obtain ⟨m, hm⟩ := hF K ι (mCoordIdeal y) D a hV hN
  obtain ⟨p, a₀, hpdeg, hp⟩ :=
    MultigradedHilbertPolynomial.proof EventualPolynomial.proof ℚ K ι Q D hQ hdim
  obtain ⟨r, hrdeg, hrcoef, hr⟩ := hL K D (hilbFn Q) p a₀ a (fun _ => (m : ℤ)) hpdeg hp
  refine ⟨m, r, hrdeg, ?_, Eventually.of_forall fun n => ?_⟩
  · have hH : ∀ i j : DecidableEq K, @hilbFn K i ι ℚ _ Q = @hilbFn K j ι ℚ _ Q := fun i j => by
      rw [Subsingleton.elim i j]
    have hg : genDeg (mCoordIdeal y) D a = eventualValue (mixedDiff (fun _ : Fin D => a) (hilbFn Q)) :=
      congrArg (fun h => eventualValue (mixedDiff (fun _ : Fin D => a) h)) (hH _ _)
    rw [hrcoef, hg]
  · obtain ⟨e⟩ := hC K ι Ω y (D + 1) ((n : ℤ) • a + fun _ => (m : ℤ)) hV
    rw [e.finrank_eq, ← hr n, ← hE ℚ K ι Q p a₀ hQ hp _ (hm n)]
    norm_cast
end NefShiftPolynomial
end GroundTheory.Heights₂.Heights.HilbertSamuel
