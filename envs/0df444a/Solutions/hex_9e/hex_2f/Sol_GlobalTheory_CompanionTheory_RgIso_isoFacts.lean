-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgIso.isoFacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:55:02.930452+00:00
-- url     : https://prove2.me/submissions/3aa8f29d-a118-44b5-82c2-502388bc8a48

import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_2d.hex_9d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IsWeightOfIntertwine
import Theorems.hex_eb.hex_1d.Thm_GlobalTheory_CompanionTheory_RgIso_iso_refl
import Theorems.hex_16.hex_9c.Thm_GlobalTheory_CompanionTheory_RgIso_iso_symm
import Theorems.hex_11.hex_2d.Thm_GlobalTheory_CompanionTheory_RgIso_iso_trans
import Theorems.hex_e2.hex_21.Thm_GlobalTheory_CompanionTheory_RgIso_scalChar_of_iso
import Theorems.hex_27.hex_34.Thm_GlobalTheory_CompanionTheory_RgIso_hasChar_of_iso
import Theorems.hex_a7.hex_44.Thm_GlobalTheory_CompanionTheory_RgIso_isSimple_of_iso
import Theorems.hex_e4.hex_2b.Thm_GlobalTheory_CompanionTheory_RgIso_locFin_of_iso
import Theorems.hex_df.hex_7d.Thm_GlobalTheory_CompanionTheory_RgIso_intWt_of_iso
import Theorems.hex_db.hex_ed.Thm_GlobalTheory_CompanionTheory_RgIso_algDS_of_iso
import Theorems.hex_8d.hex_1c.Thm_GlobalTheory_CompanionTheory_RgIso_coneDS_of_iso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgIso
open CompanionTheory.RgExh
open Formalism.REAL (GlRel qdet qminor Tm KHighest IsWeight)
open CompanionTheory.D.LK (LocFin IsMin)
open CompanionTheory.D.DSIC (KStab)
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RgIso
theorem _root_.solution : CompanionTheory.RgExh.Fin.IsoFacts := by
  intro n ε X Y Z
  exact ⟨iso_refl X, iso_symm, iso_trans, fun h => ⟨isSimple_of_iso h, isSimple_of_iso (iso_symm h)⟩,
    fun h χ => ⟨scalChar_of_iso h χ, scalChar_of_iso (iso_symm h) χ⟩,
    fun h χ => ⟨hasChar_of_iso h χ, hasChar_of_iso (iso_symm h) χ⟩,
    fun h => ⟨locFin_of_iso ε h, locFin_of_iso ε (iso_symm h)⟩,
    fun h => ⟨intWt_of_iso h, intWt_of_iso (iso_symm h)⟩,
    fun h s mu => ⟨algDS_of_iso ε h s mu, algDS_of_iso ε (iso_symm h) s mu⟩,
    fun h s mu => ⟨coneDS_of_iso ε h s mu, coneDS_of_iso ε (iso_symm h) s mu⟩⟩
end GlobalTheory.CompanionTheory.RgIso
