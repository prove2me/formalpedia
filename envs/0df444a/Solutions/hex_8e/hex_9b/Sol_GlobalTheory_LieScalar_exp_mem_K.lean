-- Prove2me | solution 1 for GlobalTheory.LieScalar.exp_mem_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:37:13.14142+00:00
-- url     : https://prove2.me/submissions/5926e887-665b-4342-9a93-6fde60b9cb69

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_1c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulNonsingInvCancelRightGram
import Definitions.hex_5a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactSubgroupsActOnFockVectorsAllSignaturesStatement
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmoothFunctionsOfClosedRightDerivatives
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_29.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasDerivAtPhiCol
import Definitions.hex_27.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieActionFockOperatorsScalarsTrace
import Theorems.hex_ea.hex_48.Thm_GlobalTheory_LieScalar_exp_conj_self
import Theorems.hex_73.hex_81.Thm_GlobalTheory_LieScalar_partK_skew
import Theorems.hex_c6.hex_8d.Thm_GlobalTheory_LieScalar_partK_comm
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_cd.hex_16.Thm_GlobalTheory_FinWeil_IsHeis_neg_left
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_b6.hex_d2.Thm_GlobalTheory_LieFock_Jm_mul_self
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators GlobalTheory.LieFock
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LieScalar
variable {n : ℕ} {F G X : Matrix (Fin n) (Fin n) ℂ} {ε : Fin n → Bool}
namespace GlobalTheory.LieScalar
theorem _root_.solution (hF : IsUnit F.det) (hG : Fᴴ * Formalism.REAL.Jm ε * F = G) (hX : Xᴴ * G + G * X = 0) (t : ℝ) :
    NormedSpace.exp (t • (F * partK F ε X * F⁻¹)) ∈ Formalism.REAL.Kset ε := by
  set Y := F * partK F ε X * F⁻¹
  have h1 : (t • Y)ᴴ = -(t • Y) := by
    rw [conjTranspose_smul, star_trivial, partK_skew hF hG hX, smul_neg]
  have hJ := Jm_mul_self ε
  refine ⟨Matrix.mem_unitaryGroup_iff'.2 ?_, ?_⟩
  · rw [Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, h1,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • Y)).neg_left, neg_add_cancel, NormedSpace.exp_zero]
  · refine (exp_conj_self hJ ?_).symm
    have e : Formalism.REAL.Jm ε * Y * Formalism.REAL.Jm ε = Y := by
      rw [← partK_comm hF, Matrix.mul_assoc, hJ, Matrix.mul_one]
    rw [Matrix.mul_smul, Matrix.smul_mul, e]
end GlobalTheory.LieScalar
