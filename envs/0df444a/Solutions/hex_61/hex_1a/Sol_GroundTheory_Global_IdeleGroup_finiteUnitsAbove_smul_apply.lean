-- Prove2me | solution 1 for GroundTheory.Global.IdeleGroup.finiteUnitsAbove_smul_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:38:00.567603+00:00
-- url     : https://prove2.me/submissions/53be37ae-1824-43e8-9785-7a7aa088e043

import Mathlib
import Definitions.hex_f2.hex_11.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Galois
import Definitions.hex_74.hex_af.Def_GroundTheory_GlobalFields_IdeleGroups_StandardOpenEquiv
import Definitions.hex_b5.hex_46.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places
import Theorems.hex_d3.hex_eb.Thm_GroundTheory_Global_AdeleBaseChange_smul_snd_eq_galHom
import Theorems.hex_2b.hex_ae.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsAbove_smul_def
import Theorems.hex_aa.hex_db.Thm_GroundTheory_Global_SemiLocal_galEquiv_apply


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
theorem _root_.solution (σ : L ≃ₐ[K] L)
    (y : (w : PlacesOver L v) → (w.1.adicCompletion L)ˣ) (w : PlacesOver L v) :
    (((σ • y) (σ • w) : ((σ • w).1.adicCompletion L)ˣ) : (σ • w).1.adicCompletion L) =
      galEquiv v σ w.1 (σ • w).1 rfl (y w) := by
  rw [finiteUnitsAbove_smul_def, coe_finiteProjAbove_apply, coe_smul_idele,
    smul_snd_eq_galHom σ _ w.1 (σ • w).1 rfl, coe_finiteEmbedAbove_snd, galEquiv_apply]
end GroundTheory.Global.IdeleGroup
