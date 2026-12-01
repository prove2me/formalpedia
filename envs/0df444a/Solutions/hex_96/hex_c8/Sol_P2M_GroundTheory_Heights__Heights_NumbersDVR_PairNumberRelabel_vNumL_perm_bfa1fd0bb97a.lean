-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabel_vNumL_perm_bfa1fd0bb97a
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T03:44:52.879224+00:00
-- url     : https://prove2.me/submissions/3966b34f-405d-46af-8b05-37a5ead395ca

import Mathlib
import Definitions.hex_f7.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsPairNumberRelabel
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_b0.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PRenameMultiHomog
import Definitions.hex_b5.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PRenameMultiProjPrime
import Definitions.hex_ad.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PExistsUniqueRelabel
import Definitions.hex_f5.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumberRelabel
import Theorems.hex_f1.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_vNumL_perm_2f982afad210
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.NumbersDVR.PairNumberRelabel
variable {K : Type*} [DecidableEq K] {ι : K → Type*}
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
theorem solution (W : Ideal (MRing ι O)) {l₁ l₂ : List (K → ℤ)} (p : l₁.Perm l₂) :
    vNumL W l₁ = vNumL W l₂ := by
  first
  | exact P2M_GroundTheory_Heights__Heights_NumbersDVR_vNumL_perm_2f982afad210
  | exact @P2M_GroundTheory_Heights__Heights_NumbersDVR_vNumL_perm_2f982afad210
  | (apply P2M_GroundTheory_Heights__Heights_NumbersDVR_vNumL_perm_2f982afad210 <;> first | assumption | infer_instance)
  | simpa using P2M_GroundTheory_Heights__Heights_NumbersDVR_vNumL_perm_2f982afad210
  | (intros; apply P2M_GroundTheory_Heights__Heights_NumbersDVR_vNumL_perm_2f982afad210 <;> first | assumption | infer_instance)
  | (intros; simp_all [P2M_GroundTheory_Heights__Heights_NumbersDVR_vNumL_perm_2f982afad210])
