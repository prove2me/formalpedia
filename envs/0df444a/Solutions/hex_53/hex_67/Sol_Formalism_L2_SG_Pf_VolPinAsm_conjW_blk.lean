-- Prove2me | solution 1 for Formalism.L2.SG.Pf.VolPinAsm.conjW_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:55:44.154426+00:00
-- url     : https://prove2.me/submissions/39a86565-7f32-438d-9479-53b43ea0cc94

import Mathlib
import Definitions.hex_a5.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_VolumeDictionaryLuDecomposition
import Definitions.hex_c4.hex_4a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IndexCocycleOrbits_PtEntryExists
import Definitions.hex_ed.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdmNPf
import Definitions.hex_05.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_91.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BlkOfOfPtEntry
import Theorems.hex_90.hex_6a.Thm_Formalism_L2_SG_Pf_VolPinAsm_blkOf_mono
import Theorems.hex_62.hex_d9.Thm_Formalism_L2_SG_Pf_VolPinAsm_blkOf_of_ptEntry
import Theorems.hex_5a.hex_ac.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_ptMat_det
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.PairVal Formalism.L2.SG.Pf.StabilizerIndexVolumes
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.VolPinAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.Pf.VolPinAsm
theorem _root_.solution {w : Point D.host.E (D.R.rS + 1)} {β : GLR D} (hβ : β ∈ StSet (ptMat w))
    (c d : Fin (D.R.rS + 1)) (hcd : c < d)
    (hb : Formalism.L2.SG.RealObj.blkOf w.1 c.1 ≠ Formalism.L2.SG.RealObj.blkOf w.1 d.1) :
    ((ptMat w)⁻¹ * (β : MatR D) * ptMat w) c d = 0 := by
  obtain ⟨hlo, -⟩ := hβ
  have hWu : IsUnit (ptMat w).det := isUnit_iff_ne_zero.mpr (Formalism.L2.SG.Pf.StabilizerIndexVolumes.ptMat_det w)
  haveI : Invertible (ptMat w) := Matrix.invertibleOfIsUnitDet _ hWu
  have hWb : ∀ i j : Fin (D.R.rS + 1), ptMat w i j ≠ 0 →
      Formalism.L2.SG.RealObj.blkOf w.1 i.1 = Formalism.L2.SG.RealObj.blkOf w.1 j.1 :=
    fun i j h => blkOf_of_ptEntry w.1 i.1 j.1 h
  have bt1 : (ptMat w).BlockTriangular (fun i : Fin (D.R.rS + 1) => Formalism.L2.SG.RealObj.blkOf w.1 i.1) := by
    intro i j h
    by_contra hne
    exact h.ne' (hWb i j hne)
  have bt2 : (ptMat w).BlockTriangular
      (fun i : Fin (D.R.rS + 1) => OrderDual.toDual (Formalism.L2.SG.RealObj.blkOf w.1 i.1)) := by
    intro i j h
    by_contra hne
    exact (show Formalism.L2.SG.RealObj.blkOf w.1 i.1 < Formalism.L2.SG.RealObj.blkOf w.1 j.1 from h).ne (hWb i j hne)
  have bi1 := Matrix.blockTriangular_inv_of_blockTriangular bt1
  have bi2 := Matrix.blockTriangular_inv_of_blockTriangular bt2
  have hWi : ∀ i j : Fin (D.R.rS + 1), (ptMat w)⁻¹ i j ≠ 0 →
      Formalism.L2.SG.RealObj.blkOf w.1 i.1 = Formalism.L2.SG.RealObj.blkOf w.1 j.1 := by
    intro i j h
    rcases lt_trichotomy (Formalism.L2.SG.RealObj.blkOf w.1 i.1) (Formalism.L2.SG.RealObj.blkOf w.1 j.1) with hl | he | hg
    · exact absurd (bi2 hl) h
    · exact he
    · exact absurd (bi1 hg) h
  have hcd' : Formalism.L2.SG.RealObj.blkOf w.1 c.1 < Formalism.L2.SG.RealObj.blkOf w.1 d.1 :=
    lt_of_le_of_ne (blkOf_mono w.1 c.1 d.1 hcd.le) hb
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro d' _
  rw [Matrix.mul_apply, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro c' _
  by_cases h1 : (ptMat w)⁻¹ c c' = 0
  · rw [h1, zero_mul, zero_mul]
  by_cases h2 : ptMat w d' d = 0
  · rw [h2, mul_zero]
  have e1 := hWi c c' h1
  have e2 := hWb d' d h2
  have hlt : c' < d' := by
    by_contra hle
    push_neg at hle
    have := blkOf_mono w.1 d'.1 c'.1 hle
    omega
  rw [(hlo c' d').1 hlt, mul_zero, zero_mul]
end Formalism.L2.SG.Pf.VolPinAsm
