-- Prove2me | solution 1 for GlobalTheory.BotInert.eq_emb_locEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:14:48.300475+00:00
-- url     : https://prove2.me/submissions/1ff36456-a032-4ac6-80ae-ca14c7f35dd3

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_ec.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenEqOneOfDiag
import Definitions.hex_ed.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergInvariantAdmissibleFormEqMulDiagonalIn
import Definitions.hex_36.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusOfNormEqAbs
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_8f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianSelfDualLatticeSplitPlaceDictionary
import Definitions.hex_b7.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalStabilizerMem
import Definitions.hex_f8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerLocallyCompact
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAndIwasawaOf
import Definitions.hex_75.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIsSphSec
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedDoublingIntegralInertPlace
import Definitions.hex_09.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingIntegralOrbitDecomposition
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_66.hex_8c.Thm_GlobalTheory_ThK_LemF_QuotInv_IwasawaAt_proj_eq_one_of_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
noncomputable section
open GlobalTheory GlobalTheory.BotInert
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.BotInert
theorem _root_.solution {n : ℕ} (X : Spc F E n) (v : Pl F) (g : UAtSub σ X (evFin F v)) :
    g.1 = GlobalTheory.IwLine.ofGAd σ X.J (emb σ X.Jᵀ v (GlobalTheory.LocUnitaryUnimod.locEquiv σ v X g)) := by
  obtain ⟨h1, h2⟩ := GlobalTheory.ThK.LemF.QuotInv.IwasawaAt.proj_eq_one_of_at (X := X) g.2
  rw [← MulEquiv.symm_apply_eq]
  refine GAd_ext _ _ (fun w => ?_) fun u => ?_
  · rw [h2, projArch_emb]
  · by_cases hu : u = v
    · subst hu; rw [proj_emb_self]; rfl
    · rw [h1 u hu, proj_emb_ne σ X.Jᵀ hu]
end GlobalTheory.BotInert
