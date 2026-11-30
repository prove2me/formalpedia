-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.om_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:56:12.223133+00:00
-- url     : https://prove2.me/submissions/5817d240-fcb3-4591-a5b5-4df1035a4f7c

import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_e1.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HereditaryPositivity
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_18.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BoxOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_a7.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChebyshevExtremalPolynomials
import Definitions.hex_f3.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FacSuccOfNotMem
import Definitions.hex_cf.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdditiveCharacterPsi
import Definitions.hex_6e.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AffineChangeOfVariables
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_dc.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Markov
import Definitions.hex_50.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneLevelInequality
import Definitions.hex_4d.hex_e4.Def_Formalism_LatticeTheta_ThetaShiftInversion
import Mathlib
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c7.hex_4e.Def_Formalism_LatticeRigidity_RecursionUnrestrictedFalse
import Definitions.hex_bd.hex_7a.Def_Formalism_HermitianCurvature_StatementTA
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Theorems.hex_ae.hex_33.Thm_Formalism_MainNotions_InterlacingSignCuts_herm_unitary
import Theorems.hex_c1.hex_2e.Thm_Formalism_MainNotions_InterlacingSignCuts_ip_add
import Theorems.hex_99.hex_5c.Thm_Formalism_MainNotions_InterlacingSignCuts_ip_smul
import Theorems.hex_88.hex_ad.Thm_Formalism_MainNotions_InterlacingSignCuts_ip_conj
import Theorems.hex_e9.hex_b2.Thm_Formalism_MainNotions_InterlacingSignCuts_ip_self
import Theorems.hex_97.hex_5f.Thm_Formalism_MainNotions_InterlacingSignCuts_bigCell_D
import Theorems.hex_92.hex_04.Thm_Formalism_FourierDecayAlt_P_omega_norm_formula
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_b2.hex_08.Thm_Formalism_NormUnitaryCountingLemmas_NU_ip_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.LevR
open Formalism Formalism.MainNotions Formalism.MainNotions.InterlacingSignCuts
namespace Formalism.MainNotions.InterlacingSignCuts
theorem _root_.solution (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z) (hz' : inWb k r z')
    (hT : 0 < Tz k r z) (c : Fin r → ℂ) (hc : ∀ a, c a ≠ 0) (μ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (hμ : μ ∈ UH (Hb k)) :
    (herm (Hb k) (omF k r z z' c μ) (omF k r z z' c μ)).re = Gf k r z z' (bigCell k r c μ) / Tz k r z := by
  have hμ' : μᴴ * Hb k * μ = Hb k := hμ
  have hzz := ip_self k r z hz
  have hxx : herm (Hb k) (μ *ᵥ wbPart k r z') (μ *ᵥ wbPart k r z') = -((Tz k r z' : ℝ) : ℂ) := by
    rw [herm_unitary, hμ', ip_self k r z' hz']
  have key := (Formalism.FourierDecayAlt.P.omega_norm_formula (Fin (k + 1) → ℂ) (herm (Hb k)) (ip_add k) (ip_smul k) (ip_conj k)
    (wbPart k r z) (μ *ᵥ wbPart k r z') (Tz k r z) (Tz k r z')
    (Dmin k r z z' (bigCell k r c μ) ⟨r, by omega⟩) hT hzz hxx).2
  have hom : omF k r z z' c μ = Dmin k r z z' (bigCell k r c μ) ⟨r, by omega⟩ •
      (μ *ᵥ wbPart k r z' +
        (herm (Hb k) (μ *ᵥ wbPart k r z') (wbPart k r z) / ((Tz k r z : ℝ) : ℂ)) • wbPart k r z) := by
    unfold omF prW
    rw [hzz, div_neg, neg_smul, sub_neg_eq_add]
  rw [hom, key, Complex.ofReal_re]
  unfold Gf
  rw [(bigCell_D k r z z' hz hz' c hc μ).2]
end Formalism.MainNotions.InterlacingSignCuts
