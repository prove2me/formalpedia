-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.Ht.normInf_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:33:47.335001+00:00
-- url     : https://prove2.me/submissions/e0ca97bc-f3eb-48ad-8e65-4e55ee43ca6d

import Definitions.hex_7a.hex_b4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpenAlt
import Definitions.hex_fa.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HeightGLLe
import Theorems.hex_91.hex_38.Thm_GlobalTheory_ThK_Dbl_Ht_opNorm_le
import Theorems.hex_09.hex_40.Thm_GlobalTheory_AdelicU_normInf_le_iff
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Matrix
open GlobalTheory.ThK.Dbl.Ht
variable {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ThK.Dbl.Ht
theorem _root_.solution (w : InfinitePlace F) (a : Matrix p p (w.Completion ⊗[F] E)) (b : Matrix q q (w.Completion ⊗[F] E)) :
    normInf F w (fromBlocks a 0 0 b) ≤ max (normInf F w a) (normInf F w b) :=
  (normInf_le_iff F w).2 fun τ => by
    rw [fromBlocks_map, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)]
    exact (opNorm_le _ _).trans (max_le_max ((normInf_le_iff F w).1 le_rfl τ) ((normInf_le_iff F w).1 le_rfl τ))
end GlobalTheory.ThK.Dbl.Ht
