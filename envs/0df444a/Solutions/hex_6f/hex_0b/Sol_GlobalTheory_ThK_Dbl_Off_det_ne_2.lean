-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.Off.det_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:13:29.114267+00:00
-- url     : https://prove2.me/submissions/d8f20054-7b70-4b50-a8c2-86ef337def2f

import Definitions.hex_7a.hex_b4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpenAlt
import Definitions.hex_41.hex_70.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldB
import Definitions.hex_7e.hex_42.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpen
import Theorems.hex_9d.hex_59.Thm_GlobalTheory_ThK_Dbl_Off_det_one
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Matrix PositivityTheory.ThKEnd
open GlobalTheory.ThK.Dbl.Off
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
namespace GlobalTheory.ThK.Dbl.Off
theorem _root_.solution {B : Base F E} {r s : ℕ} (h : Y.IsSkew σ B r s) : Y.J.det ≠ 0 := fun z => by
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  obtain ⟨e, A, hA⟩ := h.sig w
  let q : Fin r ⊕ Fin s ≃ Fin n := finSumFinEquiv.trans (finCongr e)
  have := congrArg det (show (Aᵀ.submatrix id q * (Complex.I • Y.J.map (B.emb w).1).submatrix q q) * (A.map star).submatrix q id =
      fromBlocks 1 0 0 (-1) by
    rw [submatrix_mul_equiv, submatrix_mul_equiv]; exact hA)
  rw [det_mul, det_mul, det_submatrix_equiv_self, det_smul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero, mul_zero,
    mul_zero, zero_mul, det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, det_neg, Matrix.det_one, mul_one] at this
  exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero) this.symm
end GlobalTheory.ThK.Dbl.Off
