-- Prove2me | solution 1 for GroundTheory.Global.IdeleGroup.finiteProjAbove_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:58:42.462545+00:00
-- url     : https://prove2.me/submissions/92fb0fdf-1df0-46e3-89e8-ad4a786ad19c

import Mathlib
import Definitions.hex_f2.hex_11.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Galois
import Definitions.hex_74.hex_af.Def_GroundTheory_GlobalFields_IdeleGroups_StandardOpenEquiv
import Definitions.hex_b5.hex_46.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum AdeleBaseChange SemiLocal
open scoped NumberField.AdeleRing RestrictedProduct
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open GroundTheory.Global.IdeleGroup
variable (v : HeightOneSpectrum (𝓞 K))
namespace GroundTheory.Global.IdeleGroup
theorem _root_.solution (σ : L ≃ₐ[K] L) (x : IdeleGroup L) :
    finiteProjAbove v (σ • x) = σ • finiteProjAbove v x :=
  finiteProjAbove_smul_congr v σ (finiteProjAbove_finiteEmbedAbove v _).symm
end GroundTheory.Global.IdeleGroup
