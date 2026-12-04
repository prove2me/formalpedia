-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabIntLat.blk_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:20:05.182485+00:00
-- url     : https://prove2.me/submissions/24ebaf84-20f6-4ebe-bd05-f54961af82c5

import Mathlib
import Definitions.hex_37.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MemDdPowMulQd
import Definitions.hex_bc.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfLocGlob
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_55.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NegOnePowMulSelf
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_04.hex_6c.Thm_Formalism_L2_SG_Pf_BlockPermutation_X_of_st
import Theorems.hex_eb.hex_f7.Thm_Formalism_L2_SG_Pf_BlockPermutation_ptMat_isUnit
import Theorems.hex_9d.hex_d7.Thm_Formalism_L2_SG_Pf_BlockPermutation_st_of_X
import Theorems.hex_02.hex_dd.Thm_Formalism_L2_SG_PtCell_loU_det
import Theorems.hex_6a.hex_c3.Thm_Formalism_L2_SG_PtCell_loU_inv
import Theorems.hex_fa.hex_c5.Thm_Formalism_L2_SG_PtCell_upU_det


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.PtCell Formalism.L2.SG.RealObj
  Formalism.L2.SG.Pf.BlockPermutation Formalism.L2.SG.Pf.StabIntSh
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabIntLat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (w : Point D.host.E (D.R.rS + 1))
namespace Formalism.L2.SG.Pf.StabIntLat
theorem _root_.solution {X : MatR D} (hU : UpU X) (hB : IsBlockDiagonalMatrix w X) : IsBlockDiagonalMatrix w X⁻¹ := by
  obtain ⟨hlo, hXi, hW, -⟩ := st_of_X w hU hB
  set β := ptMat w * X * (ptMat w)⁻¹
  have hu := ptMat_isUnit w
  have hβd : IsUnit β.det := by rw [loU_det (show LoU β from hlo)]; exact isUnit_one
  have hXd : IsUnit X.det := by rw [upU_det hU]; exact isUnit_one
  have hW' : β⁻¹ * ptMat w * X = ptMat w := by
    have : ptMat w * X⁻¹ = β⁻¹ * ptMat w := by
      calc ptMat w * X⁻¹ = β⁻¹ * (β * ptMat w * X⁻¹) := by
            rw [Matrix.mul_assoc β]; exact (Matrix.nonsing_inv_mul_cancel_left β _ hβd).symm
        _ = β⁻¹ * ptMat w := by rw [hW]
    rw [← this, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hXd, Matrix.mul_one]
  obtain ⟨h1, -, h3⟩ := X_of_st w (loU_inv (show LoU β from hlo)) hU hW'
  rw [h1] at h3
  exact h3
end Formalism.L2.SG.Pf.StabIntLat
