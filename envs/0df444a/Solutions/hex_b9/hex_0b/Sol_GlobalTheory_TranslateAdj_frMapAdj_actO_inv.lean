-- Prove2me | solution 1 for GlobalTheory.TranslateAdj.frMapAdj_actO_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:16:22.562634+00:00
-- url     : https://prove2.me/submissions/a5bdcc0e-a9eb-4bb0-bd42-5d04c28d8302

import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_09.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaPairingInvariant
import Definitions.hex_82.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DatP
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_04.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterEmbeddingCompat
import Definitions.hex_95.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameMapAdjointTranslateInvEqMulFrameMatrix
import Theorems.hex_2d.hex_e0.Thm_GlobalTheory_TranslateAdj_frameAdjoint_translate_mul_frameConj_algebra
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory.BadPlace
open Classical
open GlobalTheory GlobalTheory.TranslateAdj
namespace GlobalTheory.TranslateAdj
theorem _root_.solution : ∀ (D : D7) (V W : HSp D) (βV : GL (Fin V.rank) (Formalism.IndefR.Lev.EAf D)) (βW : GL (Fin W.rank) (Formalism.IndefR.Lev.EAf D)) (k : GA D W) (x : WO V W), frMapAdj V W βV βW (actO V W 1 k⁻¹ x) = (HMul.hMul (frMapAdj V W βV βW x) (HMul.hMul (HMul.hMul ((βW)⁻¹).val ((Formalism.L2.Theta.mt W k).map (toEAf D))) (βW).val : Matrix (Fin (W).rank) (Fin (W).rank) (Formalism.IndefR.Datum.EAf D)) : Matrix (Fin V.rank) (Fin W.rank) (Formalism.IndefR.Datum.EAf D)) := by
  intro D V W βV βW k x
  have hU : Formalism.UG.cT (cA D) (Formalism.L2.Theta.mt W k⁻¹) * W.gram.map (incA D) * Formalism.L2.Theta.mt W k⁻¹ =
      W.gram.map (incA D) := (show HR (AF D.host.F) D.sp.cm.sig W.gram from k⁻¹).2
  have hi : Formalism.L2.Theta.mt W k⁻¹ * Formalism.L2.Theta.mt W k = 1 := by
    show Formalism.L2.Theta.mt W (k⁻¹ * k) = 1
    rw [inv_mul_cancel]; rfl
  have hkey : ((Formalism.L2.Theta.mt W k⁻¹).map (cA D)).transpose * W.gram.map (incA D) =
      W.gram.map (incA D) * Formalism.L2.Theta.mt W k := by
    calc _ = Formalism.UG.cT (cA D) (Formalism.L2.Theta.mt W k⁻¹) * W.gram.map (incA D) *
          (Formalism.L2.Theta.mt W k⁻¹ * Formalism.L2.Theta.mt W k) := by rw [hi, Matrix.mul_one]; rfl
      _ = _ := by rw [← Matrix.mul_assoc, hU]
  have hmt1 : Formalism.L2.Theta.mt V (1 : GA D V)⁻¹ = 1 := by rw [inv_one]; rfl
  exact frameAdjoint_translate_mul_frameConj_algebra (cA D) (toEAf D) ((V.gram⁻¹).map (incA D)) (W.gram.map (incA D)) (Formalism.L2.Theta.mt W k)
    (Formalism.L2.Theta.mt W k⁻¹) (Formalism.L2.Theta.mt V (1 : GA D V)⁻¹) x βV βW hkey hmt1
end GlobalTheory.TranslateAdj
