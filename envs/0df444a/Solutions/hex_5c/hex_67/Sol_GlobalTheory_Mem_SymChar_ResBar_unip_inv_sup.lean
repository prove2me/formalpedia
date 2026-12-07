-- Prove2me | solution 1 for GlobalTheory.Mem.SymChar.ResBar.unip_inv_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:19:06.153647+00:00
-- url     : https://prove2.me/submissions/ea205005-e042-4cb7-bc42-08e395ac9197

import Mathlib
import Definitions.hex_3f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OtherInstanceCharacterEqPsiSymmetricArgument
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_3b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsMatrixModPlaceInFamilyInvStatement
import Definitions.hex_27.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjIdempotentSubOneMemPlaceIdealStatement
import Definitions.hex_f3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianE0SymmetricFrameStatement
import Definitions.hex_8c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianZ0SymmetricFrameStatement
import Definitions.hex_df.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormMiddleSymmetricFrameNotOneAtStatement
import Definitions.hex_bd.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymEdgeConjWeightedSumEqFlagAndUnipotentPairsStatement
import Definitions.hex_99.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricCharResidueConjEqWeightedUnipotentSum
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SymChar GlobalTheory.Mem.SymChar.ResBar
variable {D : D7}
namespace GlobalTheory.Mem.SymChar.ResBar
theorem _root_.solution {κ : Type} [CommRing κ] {r : ℕ} {N : GL (Fin r) κ} (hN : N ∈ unip κ r) (i j : Fin r)
    (hij : j.val = i.val + 1) :
    ((N⁻¹ : GL (Fin r) κ) : Matrix (Fin r) (Fin r) κ) i j = -(N : Matrix (Fin r) (Fin r) κ) i j := by
  have hi := Subgroup.inv_mem _ hN
  have h := unip_mul_entry hi hN (i := i) (j := j) (show i.val < j.val by omega) (fun l h1 h2 => by
    exfalso
    have : i.val < l.val := h1
    have : l.val < j.val := h2
    omega)
  rw [inv_mul_cancel, Units.val_one, Matrix.one_apply_ne (by intro e; rw [e] at hij; omega)] at h
  linear_combination -h
end GlobalTheory.Mem.SymChar.ResBar
