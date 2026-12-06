-- Prove2me | solution 2 for PositivityTheory.SA.isInducing_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:48:48.090485+00:00
-- url     : https://prove2.me/submissions/169de360-6021-4c61-b58f-332223fb5dbb

import Definitions.hex_76.hex_7c.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_UnitaryDensity_Cayley
import Definitions.hex_1e.hex_6e.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ConstOfGood
import Definitions.hex_6f.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_UniqPlugPl
import Definitions.hex_b7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryMatrixEqProdQuasiReflectionsStatement
import Definitions.hex_8d.hex_ea.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_UnitaryDensity_EqTopOfLines
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SA
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
namespace PositivityTheory.SA
theorem _root_.solution (hJ : J.det ≠ 0) : IsInducing (mat : UA σ J → _) := by
  have : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ _ _
  have : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) _
  have cc : Continuous (cA σ : AE F E → AE F E) := IsModuleTopology.continuous_of_linearMap (cA σ).toLinearMap
  have hu : IsUnit (incM F J).det := by
    rw [incM, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hJ.isUnit.map _
  have h1 : IsInducing fun g : UA σ J => Units.embedProduct _ g.1 :=
    Units.isInducing_embedProduct.comp IsInducing.subtypeVal
  refine IsInducing.of_comp (g := fun M => (M, MulOpposite.op (incM F J * M.map (cA σ) * (incM F J)⁻¹)ᵀ))
    (Units.continuous_val.comp continuous_subtype_val) (continuous_id.prodMk (MulOpposite.continuous_op.comp
      ((continuous_const.matrix_mul (continuous_id.matrix_map cc)).matrix_mul continuous_const).matrix_transpose)) ?_
  convert h1 using 1
  funext g
  refine Prod.ext rfl (congrArg MulOpposite.op (Units.inv_eq_of_mul_eq_one_left ?_).symm)
  have hg : (mat g)ᵀ * incM F J * (mat g).map (cA σ) = incM F J := g.2
  change _ * mat g = 1
  rw [← Matrix.transpose_transpose (mat g), ← Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hg, Matrix.mul_nonsing_inv _ hu, Matrix.transpose_one]
end PositivityTheory.SA
