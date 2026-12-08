-- Prove2me | solution 1 for GlobalTheory.FrameDiag.coord_zmod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T01:47:55.342911+00:00
-- url     : https://prove2.me/submissions/d2b32c2e-be76-4ff8-9a86-409796b630b2

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_cb.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuProj
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProjectionMovesTypeVectorsModLevel
import Definitions.hex_77.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnsCharacterEqLinkedFrameCharacter
import Definitions.hex_03.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntAfApproxInterUnitConj
import Definitions.hex_ac.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RestrictedBlockUnipotentSymmetric
import Definitions.hex_02.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ScalWIdent
import Definitions.hex_df.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrameMatrixDiagonalModLevelOfDiagonalAction
import Theorems.hex_1f.hex_d0.Thm_GlobalTheory_FrameDiag_hatL_eq
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_12.hex_26.Thm_GlobalTheory_FlagBasis_Cong_hatL_eq
import Theorems.hex_bf.hex_49.Thm_GlobalTheory_FlagBasis_GramLift_hatL_eq
import Theorems.hex_ec.hex_69.Thm_GlobalTheory_RowIndex_mem_mL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.DIV GlobalTheory.FlagBasis GlobalTheory.LevNorm
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FrameDiag
namespace GlobalTheory.FrameDiag
theorem _root_.solution (I : AutInst) (g : ℕ) {β : GL (Fin I.n) (I.E ⊗[I.F] Af I.F)} (hβ : IsFrame β I.L) {v : VA I}
    (hv : v ∈ mL I g) (i : Fin I.n) :
    ZMod' I g ((((β⁻¹ : GL (Fin I.n) (I.E ⊗[I.F] Af I.F)) : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Af I.F)) *ᵥ v) i) := by
  obtain ⟨z, hz, rfl⟩ := GlobalTheory.RowIndex.mem_mL.1 hv
  have hz' : z ∈ Formalism.L2.Herm.hatL (F := I.F) I.L := by rw [hatL_eq]; exact hz
  refine ⟨_, (hβ z).1 hz' i, ?_⟩
  rw [Matrix.mulVec_smul]
  rfl
end GlobalTheory.FrameDiag
