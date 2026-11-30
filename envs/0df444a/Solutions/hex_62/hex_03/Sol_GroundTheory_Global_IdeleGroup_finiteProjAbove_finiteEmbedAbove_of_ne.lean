-- Prove2me | solution 1 for GroundTheory.Global.IdeleGroup.finiteProjAbove_finiteEmbedAbove_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:01:22.062903+00:00
-- url     : https://prove2.me/submissions/394aff6c-fc21-4856-8f4c-cdef4f848883

import Mathlib
import Definitions.hex_f2.hex_11.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Galois
import Definitions.hex_74.hex_af.Def_GroundTheory_GlobalFields_IdeleGroups_StandardOpenEquiv
import Definitions.hex_b5.hex_46.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places
import Theorems.hex_4f.hex_f4.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedAbove_snd_of_not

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
theorem _root_.solution {v v' : HeightOneSpectrum (𝓞 K)} (h : v' ≠ v)
    (y : (w : PlacesOver L v) → (w.1.adicCompletion L)ˣ) :
    finiteProjAbove v' (finiteEmbedAbove v y) = 1 := by
  funext u
  refine Units.ext ?_
  rw [coe_finiteProjAbove_apply, coe_finiteEmbedAbove_snd_of_not v y]
  · rfl
  · intro hu
    exact h ((below_eq_iff u.1 v').2 u.2 ▸ (below_eq_iff u.1 v).2 hu)
end GroundTheory.Global.IdeleGroup
