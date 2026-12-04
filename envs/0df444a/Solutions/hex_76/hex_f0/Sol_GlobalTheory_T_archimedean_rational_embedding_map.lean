-- Prove2me | solution 1 for GlobalTheory.T.archimedean_rational_embedding_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:30:09.654138+00:00
-- url     : https://prove2.me/submissions/711c34d8-f387-48b9-92cc-350431180dc4

import Mathlib
import Definitions.hex_e3.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanRationalEmbeddingMap
import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
import Definitions.hex_c8.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanRationalEmbeddingMapStatement
import Theorems.hex_bf.hex_73.Thm_GlobalTheory_CompanionTheory_CFin_archMat_projArch_ratEmb
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.CFin
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (γ : GRat σ J) (w : InfinitePlace F) (τ : EmbOver E w), archMat σ J τ (projArch σ J w (ratEmb σ J γ)) = γ.1.1.map τ.1 := by
  first | exact @GlobalTheory.CompanionTheory.CFin.archMat_projArch_ratEmb | exact GlobalTheory.CompanionTheory.CFin.archMat_projArch_ratEmb | (intros; apply GlobalTheory.CompanionTheory.CFin.archMat_projArch_ratEmb <;> assumption)
end _root_.GlobalTheory.T
