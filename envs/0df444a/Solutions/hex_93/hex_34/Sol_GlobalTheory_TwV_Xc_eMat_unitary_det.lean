-- Prove2me | solution 1 for GlobalTheory.TwV.Xc.eMat_unitary_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:26:00.780792+00:00
-- url     : https://prove2.me/submissions/1f0c9ea7-4b4a-4061-9326-1e45263a4ea5

import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_c2.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ToMatrixCoMulSymm
import Theorems.hex_a8.hex_04.Thm_GlobalTheory_TwV_Xc_Emat_gram_of_orth
import Theorems.hex_bd.hex_a8.Thm_GlobalTheory_TwV_Xc_Emat_toMatrix_toLE
import Theorems.hex_cc.hex_86.Thm_P2M_GlobalTheory_TwV_Xc_Emat_unit_mat__19d442a01208
import Theorems.hex_f0.hex_82.Thm_GlobalTheory_TwV_Xc_Emat_star_eq_cT
import Theorems.hex_63.hex_67.Thm_GlobalTheory_TwV_Xc_Emat_orth_of_gram
import Theorems.hex_7f.hex_85.Thm_GlobalTheory_TwV_Xc_Emat_toMatrix_stdG
import Theorems.hex_15.hex_93.Thm_GlobalTheory_TwV_Xc_Emat_toMatrix_co_mul_symm
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG Formalism.L2.DIV Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
open GlobalTheory.TwV.Xc.Emat
namespace GlobalTheory.TwV.Xc
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (σ : E →+* E), (∀ x, σ x = star x) → ∀ (a N : ℕ) (hr : a = N) (J : Matrix (Fin N) (Fin N) E) (crd : GL (Fin N) E), cT σ crd.1 * crd.1 = J → IsOrthCo σ J (stdCo σ J) ∧ ∀ g ∈ UJ σ J, eMat hr σ J g * star (eMat hr σ J g) = 1 ∧ (eMat hr σ J g).det = g.1.det := by
  intro E _ _ _ σ hσ a N hr J crd hcrd
  subst hr
  have hco : IsOrthCo σ J (stdCo σ J) := by
    refine Classical.epsilon_spec (p := IsOrthCo σ J) ⟨toLE crd, ?_⟩
    refine orth_of_gram σ J _ ?_
    rw [toMatrix_toLE]
    exact hcrd
  refine ⟨hco, fun g hg => ?_⟩
  have hg' : star (g : Matrix (Fin a) (Fin a) E) * J * (g : Matrix (Fin a) (Fin a) E) = J := by
    rw [star_eq_cT σ hσ]
    exact hg
  unfold eMat
  rw [toMatrix_stdG]
  refine ⟨unit_mat' rfl _ _ _ J (gram_of_orth σ hσ J _ hco) hg' (toMatrix_co_mul_symm _), ?_⟩
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, toMatrix_co_mul_symm,
    Matrix.det_one, one_mul]
end GlobalTheory.TwV.Xc
