-- Prove2me | solution 1 for P2M_PositivityTheory_SiegelWeilFormula_KFP_cw_line__3d63673e3334
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:37:08.650605+00:00
-- url     : https://prove2.me/submissions/d715a4fa-3095-478e-8a42-8f42277c98e3

import Definitions.hex_68.hex_2b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FiniteLineActions_GeoRot
import Definitions.hex_44.hex_47.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FiniteLineActions_DZMulDZInv
import Definitions.hex_24.hex_08.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FiniteLineActions_GeoLine
import Theorems.hex_26.hex_e8.Thm_P2M_PositivityTheory_SiegelWeilFormula_KFP_cw_add__edf4bbce0cf3
import Theorems.hex_c6.hex_33.Thm_P2M_PositivityTheory_SiegelWeilFormula_KFP_cw_mul__9fa95ec1586b
import Theorems.hex_2d.hex_5c.Thm_P2M_PositivityTheory_SiegelWeilFormula_KFP_cw_transpose__001b75028718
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
open scoped TensorProduct NNReal Matrix SchwartzMap Classical InnerProductSpace
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KFP
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ}
namespace PositivityTheory.SiegelWeilFormula.KFP
theorem _root_.solution (w : InfinitePlace F) (P Q : Mx F E d.m d.n) :
    d.cw w (P * (incM F d.b.1.toCols₂)ᵀ + Q * (incM F d.b.1.toCols₁)ᵀ) =
      Matrix.fromCols (d.cw w Q) (d.cw w P) * (d.cw w (incM F d.b.1))ᵀ := by
  rw [cw_add', cw_mul', cw_mul', cw_transpose', cw_transpose']
  conv_rhs => rw [← Matrix.fromCols_toCols (d.cw w (incM F d.b.1)), Matrix.transpose_fromCols,
    Matrix.fromCols_mul_fromRows]
  rw [add_comm]
  rfl
end PositivityTheory.SiegelWeilFormula.KFP
