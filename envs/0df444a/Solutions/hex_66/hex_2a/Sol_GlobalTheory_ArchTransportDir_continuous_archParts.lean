-- Prove2me | solution 1 for GlobalTheory.ArchTransportDir.continuous_archParts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:29:09.78147+00:00
-- url     : https://prove2.me/submissions/afe1aedc-c23d-44ed-b1b7-20d6d184e15e

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleJoinZero
import Definitions.hex_10.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationDarbouxCoordinates
import Theorems.hex_97.hex_6a.Thm_GlobalTheory_ArchTransportDir_continuous_toMixed
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.ArchTransportDir
variable (F : Type) [Field F] [NumberField F]
variable {F} {κ : Type} [Fintype κ]
local notation "toM" => InfiniteAdeleRing.ringEquiv_mixedSpace F
namespace GlobalTheory.ArchTransportDir
theorem _root_.solution : Continuous (archParts (F := F) (κ := κ)) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
  · exact (continuous_toMixed F).comp (continuous_fst.comp ((continuous_apply i).comp continuous_fst))
  · exact (continuous_toMixed F).comp (continuous_fst.comp ((continuous_apply i).comp continuous_snd))
end GlobalTheory.ArchTransportDir
