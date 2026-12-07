-- Prove2me | solution 1 for GlobalTheory.LocFrame.eq_locGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:17:02.14849+00:00
-- url     : https://prove2.me/submissions/d863f6a5-0036-464a-a86b-bf898bf8ce32

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_56.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FourierJacobiAverage
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_95.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalBasic
import Definitions.hex_75.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfMemSB
import Definitions.hex_b1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExDownExUpAndExUpExDown
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardAdelicCharacterLocalComponentNeOne
import Definitions.hex_13.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemLevelFunOfIsAutFun
import Definitions.hex_e6.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsHermitianAuxiliaryVectorSystemBesselVectors
import Theorems.hex_4c.hex_4e.Thm_GlobalTheory_LocFrame_tensAt_mem
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_89.hex_3b.Thm_GlobalTheory_LocFrame_cols_mul_rows
import Theorems.hex_b2.hex_2a.Thm_GlobalTheory_LocFrame_conj_val
import Theorems.hex_3f.hex_cd.Thm_GlobalTheory_LocFrame_map_piW
import Theorems.hex_af.hex_09.Thm_GlobalTheory_LocFrame_map_piW_locGL
import Theorems.hex_13.hex_4f.Thm_GlobalTheory_LocFrame_mt_locGL_sub_one
import Theorems.hex_f4.hex_4a.Thm_GlobalTheory_MixModel_mt_injective
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_34.hex_66.Thm_GlobalTheory_RootEx_Radical_conj_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SplitWeil
open GlobalTheory.AdelicU (splitProj compFin splitEquiv splitEquivIn splitHom isCMExt_host)
open GlobalTheory.EmbChart (tensAt atPlace idem)
open GlobalTheory.StepData (LatFrame reGL)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocFrame
variable {D : D7} {v : HeightOneSpectrum (𝓞 D.host.F)}
variable (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v)
variable (V : HSp D)
variable {ι : Type} [Fintype ι] [DecidableEq ι] (β : LatFrame (Fv D.host.F v) ι (Fin V.rank))
namespace GlobalTheory.LocFrame
theorem _root_.solution {x : GA D V} (hx : ∀ i j, (mt V x - 1) i j ∈ locIdeal D v) {g : GL ι (Fv D.host.F v)}
    (h : (mt V x).map (piW τ) * cols β = cols β * g.val) : x = locGL V τ β g := by
  have h1 : GlobalTheory.AdelicU.proj D.sp.cm.sig V.gram v x = GlobalTheory.AdelicU.proj D.sp.cm.sig V.gram v (locGL V τ β g) := by
    refine GlobalTheory.AdelicU.splitHom_injective (isCMExt_host D) (hermND V) τ (Units.ext ?_)
    rw [← map_piW, ← map_piW, map_piW_locGL, conj_val, ← h, Matrix.mul_assoc, cols_mul_rows, Matrix.mul_one]
  refine mt_injective V (sub_left_injective (b := 1) (Matrix.ext fun i j => ?_))
  have h2 : (mt V (locGL V τ β g) - 1) i j ∈ locIdeal D v := by rw [mt_locGL_sub_one]; exact tensAt_mem _
  refine (hx i j).symm.trans (Eq.trans (congrArg _ ?_) h2)
  rw [Matrix.sub_apply, Matrix.sub_apply, map_sub, map_sub]
  exact congrArg (fun y => (GlobalTheory.AdelicU.matHom _ D.sp.cm.sig V.gram y).val i j - _) h1
end GlobalTheory.LocFrame
