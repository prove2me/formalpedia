-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgCOBlock.LeviBd.ann_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:37:53.312036+00:00
-- url     : https://prove2.me/submissions/000b7f01-b76c-40c4-ad1a-5800c8a5456b

import Mathlib
import Definitions.hex_53.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_Bdy
import Definitions.hex_4f.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_OrderedCreationCommutesPastLevi
import Definitions.hex_40.hex_de.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithTotalBoundary
import Theorems.hex_6b.hex_d9.Thm_CompanionTheory_D_LK_ann_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
open Formalism.REAL (GlRel KHighest IsWeight qdet Tm qminor)
open CompanionTheory.D.LK (Pos Cn ann cre lift bd cpt allT wt ev)
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open GlobalTheory.CompanionTheory.RgCOBlock
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgCOBlock GlobalTheory.CompanionTheory.RgCOBlock.LeviBd
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.RgCOBlock.LeviBd
theorem _root_.solution {P : Pos n → Prop} {x : Cn n V} (hx : SuppIn P x) (i : Pos n) : SuppIn P (ann i x) := by
  intro A h j hj
  exact hx _ (CompanionTheory.D.LK.ann_ne h).2 j (mem_insert_of_mem hj)
end GlobalTheory.CompanionTheory.RgCOBlock.LeviBd
