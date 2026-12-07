-- Prove2me | solution 1 for GlobalTheory.IndLine.Iwasawa.grading_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:10:01.984425+00:00
-- url     : https://prove2.me/submissions/f11032d3-70d3-43ba-b32c-69d2f7fa910d

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieElementsGenerateOneParamLines
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanEigenOrthonormalFrameExists
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchHeisenbergDerivativesExistStatement
import Definitions.hex_fa.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockToSchrodingerMapExistsOfArchHeisenbergDerivaStatement
import Definitions.hex_44.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFockVacuumLineUniqueOfHeisenbergDerivatiStatement
import Definitions.hex_61.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialSpaceEqFockImageOfArchLawsStatement
import Definitions.hex_8e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneParamSubgroupGeneratorsExistStatement
import Definitions.hex_a7.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieScalarStatement
import Definitions.hex_6e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapStarMul
import Definitions.hex_31.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDecompositionUnipotent
import Theorems.hex_a0.hex_65.Thm_GlobalTheory_IndLine_Iwasawa_Hyp_pp
import Theorems.hex_21.hex_9e.Thm_GlobalTheory_IndLine_Iwasawa_Hyp_pq
import Theorems.hex_a8.hex_3a.Thm_GlobalTheory_IndLine_Iwasawa_Hyp_px
import Theorems.hex_d7.hex_b3.Thm_GlobalTheory_IndLine_Iwasawa_Hyp_py
import Theorems.hex_4e.hex_6c.Thm_GlobalTheory_IndLine_Iwasawa_Hyp_qp
import Theorems.hex_04.hex_f9.Thm_GlobalTheory_IndLine_Iwasawa_Hyp_qq
import Theorems.hex_c6.hex_64.Thm_GlobalTheory_IndLine_Iwasawa_Hyp_qx
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_IndLine_Iwasawa_Hyp_qy
import Theorems.hex_55.hex_f8.Thm_P2M_GlobalTheory_IdemSupport_Comp_ext__fca03773c563
import Theorems.hex_69.hex_4f.Thm_P2M_GlobalTheory_IndLine_Iwasawa_Hyp_ext__f02e101d5eb6
import Theorems.hex_ce.hex_29.Thm_P2M_GlobalTheory_IndLine_Iwasawa_Hyp_p__3c8c698927f0
import Theorems.hex_7f.hex_33.Thm_P2M_GlobalTheory_IndLine_Iwasawa_Hyp_q__f8a8d2591abe
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.IndLine GlobalTheory.IndLine.Iwasawa
open Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.RealLift.OneParam
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁} {i₀ i₁ r s : ℕ}
variable {ι' : Matrix (Fin d₁) (Fin d) E}
namespace GlobalTheory.IndLine.Iwasawa
theorem _root_.solution {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {N θ : Matrix m m ℂ}
    {x y : m → ℂ} {ι : Matrix m n ℂ} {ι' : Matrix n m ℂ} (h : Hyp (starRingEnd ℂ) N x y ι ι') (hθ : θ * θ = 1)
    {θ₁ : Matrix n n ℂ} (hι : θ * ι = ι * θ₁) {c : ℂ} (hc : c ≠ 0) (hy : y = c • θ *ᵥ x) :
    Grading (prX (starRingEnd ℂ) N x y) (1 - prX (starRingEnd ℂ) N x y - prY (starRingEnd ℂ) N x y)
      (prY (starRingEnd ℂ) N x y) θ := by
  have e1 : θ *ᵥ x = c⁻¹ • y := by rw [hy, inv_smul_smul₀ hc]
  have e2 : θ *ᵥ y = c • x := by rw [hy, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hθ, Matrix.one_mulVec]
  refine ⟨h.pp, h.qq, h.pq, h.qp, rfl, hθ, h.ext' ?_ ?_ ?_⟩
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h.px, e1, Matrix.mulVec_smul, h.qy]
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h.py, e2, Matrix.mulVec_smul, h.qx, Matrix.mulVec_zero, smul_zero]
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, h.pι, hι, ← Matrix.mul_assoc, h.qι, Matrix.mul_zero, Matrix.zero_mul]
end GlobalTheory.IndLine.Iwasawa
