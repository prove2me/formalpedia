-- Prove2me | solution 1 for GlobalTheory.ThFr.per_lact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:51:03.508633+00:00
-- url     : https://prove2.me/submissions/a63515aa-aa2d-4932-9bf1-b928b35cc85b

import Mathlib
import Definitions.hex_46.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantOrthogonality
import Definitions.hex_48.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_PolyDerivSmulLetter
import Definitions.hex_79.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemIffConjugateNotMem
import Definitions.hex_6e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetOfTriangular
import Definitions.hex_c4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifferentiableOnLeftInverse
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_02.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiableOnDetHMat
import Theorems.hex_67.hex_ab.Thm_GlobalTheory_PerMove_col_mul
import Theorems.hex_fc.hex_78.Thm_GlobalTheory_PerMove_emb_mulVec
import Theorems.hex_c2.hex_04.Thm_GlobalTheory_PerMove_hermC_unitary
import Theorems.hex_d7.hex_5a.Thm_GlobalTheory_ThFr_per_apply
import Theorems.hex_f7.hex_0f.Thm_ReciprocityTheory_ChartRestriction_G_FD_AdmissibleHermitianColumns_col_mul
import Theorems.hex_63.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_col_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm omegaStd)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {g : ℕ}
variable {X}
namespace GlobalTheory.ThFr
theorem _root_.solution (x : Frame X.Ψ r) {γ : GL (Fin r) E}
    (hγ : ∀ u v, herm X.Gm ((γ : Matrix (Fin r) (Fin r) E) *ᵥ u)
      ((γ : Matrix (Fin r) (Fin r) E) *ᵥ v) = herm X.Gm u v) (v : Fin r → E) :
    per X (lact γ x) ((γ : Matrix (Fin r) (Fin r) E) *ᵥ v) = per X x v := by
  funext p
  have hm : mat (lact γ x) p.1 = (γ : Matrix (Fin r) (Fin r) E).map p.1.1 * mat x p.1 := rfl
  rw [per_apply, per_apply, PerMove.emb_mulVec, hm]
  split_ifs
  · rw [PerMove.col_mul, PerMove.hermC_unitary _ _ _ hγ]
  · have hu : IsUnit ((γ : Matrix (Fin r) (Fin r) E).map p.1.1).det :=
      (Matrix.isUnit_iff_isUnit_det _).1 (γ.isUnit.map p.1.1.mapMatrix)
    rw [Matrix.mul_inv_rev, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
end GlobalTheory.ThFr
