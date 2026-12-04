-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TensStep.resolvent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:04:35.020818+00:00
-- url     : https://prove2.me/submissions/0fb4c0db-ef12-46a5-b363-f2df43d800c9

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_b7.hex_e2.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_AntisymmetrizedProductEqFactorialSmulQdet
import Definitions.hex_ca.hex_83.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_HermitianCharacters_CharacteristicIdentity
import Definitions.hex_33.hex_bb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetTensorDecomposition
import Theorems.hex_e1.hex_88.Thm_GlobalTheory_CompanionTheory_TensStep_colOp_mul
import Theorems.hex_2a.hex_97.Thm_GlobalTheory_CompanionTheory_TensStep_colOp_diag
import Theorems.hex_18.hex_f9.Thm_GlobalTheory_CompanionTheory_TensStep_glRel_negT
import Theorems.hex_3d.hex_f7.Thm_GlobalTheory_CompanionTheory_TensStep_colOp_Tm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_c9.Thm_Formalism_REAL_qComatrix
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensStep
open GlobalTheory.CompanionTheory.Inh.CharId Formalism.REAL CompanionTheory.RgExh
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.TensStep
theorem _root_.solution {m : ℕ} (M : GMod (m + 1)) (u : ℂ) :
    colOp (coM M (u + m)) * (algebraMap ℂ _ u - om M) = diagHom (qdet (negT M) (u + m)) := by
  have e : algebraMap ℂ (Module.End ℂ (Fin (m + 1) → M.V)) u - om M =
      colOp (Tm (negT M) (u + m - m)) := by
    rw [colOp_Tm, add_sub_cancel_right]
  rw [e, colOp_mul, ← colOp_diag]
  congr 1
  funext i l
  exact qComatrix _ m (negT M) (glRel_negT M.gl) (u + m) i l
end GlobalTheory.CompanionTheory.TensStep
