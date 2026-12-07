-- Prove2me | solution 1 for GlobalTheory.WeilContF.continuous_realCh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:28:18.797312+00:00
-- url     : https://prove2.me/submissions/1fe4bf85-587c-45c8-9dd1-e7a412367fd6

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_f0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftStandardCharacterIndefinite
import Theorems.hex_3a.hex_a0.Thm_GlobalTheory_WeilContF_continuous_mixed_symm
import Theorems.hex_b7.hex_5a.Thm_GlobalTheory_WeilContF_continuous_crd_symm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.WeilContF
open Formalism.IndefR.DatumF
open scoped Topology
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] finiteFE _root_.GlobalTheory.WeilContF.modTop topRing
namespace GlobalTheory.WeilContF
theorem _root_.solution (nS nT : ℕ) : Continuous (realCh F E nS nT) := by
  refine continuous_pi fun i => continuous_pi fun j => continuous_crd_symm.comp (continuous_pi fun l => ?_)
  show Continuous fun t : Fin nT × Fin nS × Fin (Module.finrank F E) → mixedEmbedding.mixedSpace F =>
    (((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (t (i, j, l)), (0 : Af F)) : Ainf F × Af F)
  exact ((continuous_mixed_symm F).comp (continuous_apply (i, j, l))).prodMk continuous_const
end GlobalTheory.WeilContF
