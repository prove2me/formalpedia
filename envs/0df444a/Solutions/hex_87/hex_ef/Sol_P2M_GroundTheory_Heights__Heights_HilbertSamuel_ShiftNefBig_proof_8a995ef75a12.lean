-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftNefBig_proof_8a995ef75a12
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T23:32:22.532885+00:00
-- url     : https://prove2.me/submissions/a60aa3af-27a2-4335-9f89-81d259e87cef

import Mathlib
import Definitions.hex_04.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftNefBig
import Definitions.hex_84.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefPlusAmpleDegree
import Definitions.hex_18.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKodairaSection
import Definitions.hex_7f.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefOnGenericOfSemipos
import Definitions.hex_3d.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturbSemipos
import Definitions.hex_a6.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ZcombIsConjInvariantH
import Definitions.hex_57.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftNefBig
import Theorems.hex_b5.hex_64.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftedNefBig_geoNum_one_add_015b07385b79
import Theorems.hex_af.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftedNefBig_geoNum_one_one_nonneg_1daa57818519
import Theorems.hex_b9.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_FsLineLevi_proof_536c23856f50
import Theorems.hex_e3.hex_80.Thm_P2M_GroundTheory_Heights__Heights_FsLineSmooth_proof_04d97fb10246
import Theorems.hex_87.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G2_proof_817990bc0a7e
import Theorems.hex_d1.hex_00.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HermLine_zcomb_isConjInvariantH_0c799ed33455
import Theorems.hex_f2.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KodairaSection_proof_9228204bf4b3
import Theorems.hex_01.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefOnGenericOfSemipos_proof_a7229eba716d
import Theorems.hex_28.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PerturbSemipos_proof_97a0ed3a5d4c
import Theorems.hex_17.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_fsH_isConjInvariantH_e1374fea78da
import Theorems.hex_11.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_nefOnGenericDeg_of_semipos_9ec4f9edb667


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
noncomputable section
set_option linter.unusedSectionVars false
open ShiftedNefBig
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace ShiftNefBig
theorem _root_.solution (hD : GroundTheory.Heights₂.Heights.Inter.DegreeGeneric.Statement)
    (hB : NefPlusAmpleDegree.Statement) : ShiftNefBig.Statement := by
  intro K _ ι _ Ω _ y D A P0 _ har _ hP0 hs hnef hc q _
  have ha : (HermLine.zcomb A (fsH ι) (q : ℤ) 1).a = (q : ℤ) • A.a + 1 := by
    show (q : ℤ) • A.a + (1 : ℤ) • (fsH ι).a = _
    rw [one_smul]
    rfl
  refine ⟨hP0, PerturbSemipos.proof K ι P0 (mCoordIdeal y) A q 1 hs (Nat.cast_nonneg q) zero_le_one,
    HermLine.zcomb_isConjInvariantH hc (fsH_isConjInvariantH ι) _ _, ?_, ?_⟩
  · rw [ha]
    intro W hW hPW hch hdim
    rw [geoNum_one_add]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg q) (hnef W hW hPW hch hdim)) (geoNum_one_one_nonneg W)
  · rw [ha]
    exact hB K ι (mCoordIdeal y) D A.a har (nefOnGenericDeg_of_semipos NefOnGenericOfSemipos.proof hD hP0 hs) q
end ShiftNefBig
end GroundTheory.Heights₂.Heights.HilbertSamuel
