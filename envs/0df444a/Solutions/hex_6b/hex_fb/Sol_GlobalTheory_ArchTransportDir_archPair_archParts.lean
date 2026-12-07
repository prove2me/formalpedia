-- Prove2me | solution 1 for GlobalTheory.ArchTransportDir.archPair_archParts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:06:39.044268+00:00
-- url     : https://prove2.me/submissions/d6723b0a-38b6-4dbc-a551-8cec303addf7

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleJoinZero
import Definitions.hex_10.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationDarbouxCoordinates
import Theorems.hex_72.hex_4f.Thm_GlobalTheory_ArchTransportDir_arch_projection_to_mixed_space
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
theorem _root_.solution {y : (κ → AF F) × (κ → AF F)} (hy : eInf F • y = y) :
    GlobalTheory.WeilL2Words.archPair F (archParts y) = y :=
  Prod.ext (funext fun i => arch_projection_to_mixed_space (congrFun (congrArg Prod.fst hy) i))
    (funext fun i => arch_projection_to_mixed_space (congrFun (congrArg Prod.snd hy) i))
end GlobalTheory.ArchTransportDir
