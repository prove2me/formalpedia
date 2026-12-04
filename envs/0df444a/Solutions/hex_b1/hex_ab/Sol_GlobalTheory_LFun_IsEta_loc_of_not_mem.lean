-- Prove2me | solution 1 for GlobalTheory.LFun.IsEta.loc_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:16:48.44875+00:00
-- url     : https://prove2.me/submissions/43fed533-ffb1-4870-804f-ad4128b9bf98

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_e4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousSymmFinite
import Definitions.hex_e1.hex_de.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsLocalNonnormOfNonsquareAdicCompletion
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_33.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormGroupIffEverywhereNorm
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Theorems.hex_f2.hex_38.Thm_GlobalTheory_LFun_normSign_localIdele
import Theorems.hex_1e.hex_36.Thm_GlobalTheory_LFun_IsEta_eq_normSign
import Theorems.hex_eb.hex_7c.Thm_Formalism_HC_HostAx_eta_eq_neg_one_iff
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_70.hex_5a.Thm_GlobalTheory_LFun_IsEta_isHeckeF
import Theorems.hex_d4.hex_53.Thm_GlobalTheory_QuadSymbol_eta_eq_neg_one_iff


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
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.UG (IsInertAt)
open Formalism.MainNotions.SchurIrreducible (IsSplit IsUnram)
open Formalism.L2.Host (HChar IsUnitAt IsUnifAt atFin unif unif_spec aboveF upF)
open Neutral.B1 (finiteSingle localIdele)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.QuadSymbol (normGroup)
open GlobalTheory.IdeleNormChar (normSign signToCircle finComp infComp)
variable {v : HeightOneSpectrum (𝓞 F)} {w w' : HeightOneSpectrum (𝓞 E)} {η : (AF F)ˣ →* Circle}
namespace GlobalTheory.LFun
namespace IsEta
theorem _root_.solution (h2 : Module.finrank F E = 2) (h : IsEta F E η) {x : (Fv F v)ˣ}
    (hx : x ∉ normGroup F E (Fv F v)) : (toHChar η h.isHeckeF).loc v x = -1 := by
  have : Algebra.IsQuadraticExtension F E := { finrank_eq_two' := h2 }
  change Circle.toUnits (η (localIdele F v x)) = -1
  rw [h.eq_normSign, MonoidHom.comp_apply, normSign_localIdele, GlobalTheory.QuadSymbol.eta_eq_neg_one_iff.2 hx]
  exact Units.ext (congrArg (fun z : Circle => (z : ℂ)) (if_neg (by decide) :
    (if (-1 : ℤˣ) = 1 then (1 : Circle) else -1) = -1))
end IsEta
end GlobalTheory.LFun
