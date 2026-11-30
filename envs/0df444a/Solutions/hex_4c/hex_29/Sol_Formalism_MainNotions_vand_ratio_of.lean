-- Prove2me | solution 1 for Formalism.MainNotions.vand_ratio_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:13:18.226743+00:00
-- url     : https://prove2.me/submissions/00a3c359-7ac1-4a56-ab80-7d30b1563866

import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Theorems.hex_37.hex_d0.Thm_Formalism_MainNotions_vand_uS_pos
import Theorems.hex_3e.hex_5e.Thm_Formalism_MainNotions_rdE_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_e5.hex_32.Thm_Formalism_MainNotions_S_rdE_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions Formalism.MainNotions.S NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions
theorem _root_.solution (D : D7) (C1 : ℝ) (h : LocalBesselAndTopKernel.MassRatio₂ D C1) (u u' : D.what₂.Word) (τ : D.what₂.Tau) :
    vand (uS D u' τ) ≤ C1 ^ D.R.k * vand (uS D u τ) := by
  have hk : D.R.k ≠ 0 := by have := D.R.m_add_three_le_k; omega
  have hrd := rdE_pos D
  have hka : 0 < D.host.ka := by
    unfold Formalism.BasicNotions.Host.ka Formalism.BasicNotions.Host.v
    exact div_pos Real.pi_pos (by linarith)
  have hgg : 0 < gg D := by
    unfold gg
    have h0 := (D.host.g_prime 0).pos
    have h1 := (D.host.g_prime 1).pos
    positivity
  have hVV : 0 < VV D τ := by
    unfold VV
    exact mul_pos (D.dsig_pos τ) (Finset.prod_pos (fun i _ => by exact_mod_cast Nat.factorial_pos i))
  set Y : ℝ := D.host.ka ^ (-(((D.R.m : ℝ) - 1) * D.R.k + (D.R.m : ℝ) * ((D.R.m : ℝ) - 1) / 2)) *
    D.host.rdE ^ (-(((D.R.m : ℝ) - 1) / 2)) *
    gg D ^ ((D.R.k : ℝ) * D.R.m + (D.R.m : ℝ) * ((D.R.m : ℝ) - 1) / 2) * VV D τ with hY
  have hYpos : 0 < Y :=
    mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hka _) (Real.rpow_pos_of_pos hrd _))
      (Real.rpow_pos_of_pos hgg _)) hVV
  have hv := vand_uS_pos D u τ
  have hv' := vand_uS_pos D u' τ
  have eT : ∀ w : D.what₂.Word, Tcrit D w τ = (Y / vand (uS D w τ)) ^ ((1 : ℝ) / D.R.k) := fun w => rfl
  have pw : ∀ w : D.what₂.Word, 0 < vand (uS D w τ) → Tcrit D w τ ^ D.R.k = Y / vand (uS D w τ) := by
    intro w hw
    rw [eT w, one_div]
    exact Real.rpow_inv_natCast_pow (div_pos hYpos hw).le hk
  have hTpos : 0 < Tcrit D u' τ := by rw [eT u']; exact Real.rpow_pos_of_pos (div_pos hYpos hv') _
  have hT0 : 0 ≤ Tcrit D u τ := by rw [eT u]; exact (Real.rpow_pos_of_pos (div_pos hYpos hv) _).le
  have h1 : Tcrit D u τ ≤ C1 * Tcrit D u' τ := (div_le_iff₀ hTpos).mp (h u u' τ)
  have h2 := pow_le_pow_left₀ hT0 h1 D.R.k
  rw [mul_pow, pw u hv, pw u' hv'] at h2
  have h3 : Y / vand (uS D u τ) ≤ (C1 ^ D.R.k * Y) / vand (uS D u' τ) :=
    h2.trans (le_of_eq (mul_div_assoc _ _ _).symm)
  have h4 := (div_le_div_iff₀ hv hv').mp h3
  have h5 : Y * vand (uS D u' τ) ≤ Y * (C1 ^ D.R.k * vand (uS D u τ)) := by linarith
  exact le_of_mul_le_mul_left h5 hYpos
end Formalism.MainNotions
