-- Prove2me | solution 1 for GlobalTheory.LFun.finMat_map_compAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:23:53.13936+00:00
-- url     : https://prove2.me/submissions/710fc778-4a3d-4a0f-8007-988fe8703608

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_30.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralTensorAdelesEqAdelicCompletionOne
import Definitions.hex_7c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHeckeOpFullDualLab
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_cd.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSatVecUOfDiag
import Definitions.hex_af.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEigenSysOfHeckeLin
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_2c.hex_65.Thm_GlobalTheory_LFun_finAdEquiv_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.LFun
theorem _root_.solution (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 E)} (h : w.under (𝓞 F) = v) (g : GAd σ J) :
    (Formalism.MainNotions.StandardLattice.finMat σ J g).map (compAt F w) = (locMat σ J h (proj σ J v g)).1 := by
  rw [← projFinLoc_projFin]
  exact Matrix.ext fun i j => finAdEquiv_apply h _
end GlobalTheory.LFun
