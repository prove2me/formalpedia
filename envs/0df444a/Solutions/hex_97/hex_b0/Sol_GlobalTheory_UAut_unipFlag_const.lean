-- Prove2me | solution 1 for GlobalTheory.UAut.unipFlag_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:39:13.875836+00:00
-- url     : https://prove2.me/submissions/eaf3f7b8-99c0-4fd3-a0d4-30db49710889

import Mathlib
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Definitions.hex_0f.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactUnipFlag
import Theorems.hex_9b.hex_35.Thm_GlobalTheory_UAut_lower_iff
import Theorems.hex_b9.hex_ca.Thm_GlobalTheory_UAut_form_mul_of_mul_cols
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.Mem.UnipCocompact
open Formalism.UG (cT cT_mul cT_one)
open scoped TensorProduct
open GlobalTheory GlobalTheory.UAut
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ}
variable {σ J}
namespace GlobalTheory.UAut
theorem _root_.solution (C : Matrix (Fin n) (Fin r) E) (c : ℕ) : unipFlag σ J C (fun _ => c) = unipRad σ J C := by
  rw [unipFlag, unipRad]
  congr 1
  ext g
  have h1 : ∀ m : Matrix (Fin n) (Fin n) (AF F ⊗[F] E), (∃ A : Matrix (Fin r) (Fin r) (AF F ⊗[F] E),
      (∀ j i, c ≤ c → A j i = 0) ∧ m * adMat F C = adMat F C * A) ↔ m * adMat F C = 0 := fun m =>
    ⟨fun ⟨A, hA, e⟩ => by rw [e, show A = 0 from Matrix.ext fun j i => hA j i le_rfl, Matrix.mul_zero],
      fun e => ⟨0, fun _ _ _ => rfl, by rw [e, Matrix.mul_zero]⟩⟩
  refine (and_congr (lower_iff.trans (h1 _)) Iff.rfl).trans ⟨fun h => ⟨h.1, ?_, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have e : (matHom _ σ J g).1 * adMat F C = adMat F C * (1 : Matrix (Fin r) (Fin r) (AF F ⊗[F] E)) := by
    have := h.1
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this
    rw [this, Matrix.mul_one]
  have e2 := form_mul_of_mul_cols e
  have hi : (matHom _ σ J g⁻¹).1 * (matHom _ σ J g).1 = 1 := Units.inv_mul g.1
  rw [_root_.Formalism.UG.cT_one, Matrix.one_mul] at e2
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero]
  conv_lhs => rw [← e2, Matrix.mul_assoc, hi, Matrix.mul_one]
end GlobalTheory.UAut
