-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgCOBlock.LeviBd.lF_ann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:34:15.302574+00:00
-- url     : https://prove2.me/submissions/659371a5-c014-4200-8af8-94f8c6d5cee2

import Mathlib
import Definitions.hex_53.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_Bdy
import Definitions.hex_4f.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_OrderedCreationCommutesPastLevi
import Definitions.hex_40.hex_de.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithTotalBoundary
import Theorems.hex_29.hex_77.Thm_GlobalTheory_CompanionTheory_RgCOBlock_LeviBd_adL_ann
import Theorems.hex_77.hex_98.Thm_GlobalTheory_CompanionTheory_RgCOBlock_LeviBd_lift_mul_ann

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
theorem _root_.solution (E : Fin n → Fin n → Module.End ℂ V) (p q : Fin n) (l : Pos n) :
    (lF E p q * ann l - ann l * lF E p q : Module.End ℂ (Cn n V)) = -∑ i : Pos n, adC p q i l • ann i := by
  rw [← adL_ann, lF, add_mul, mul_add, lift_mul_ann]
  abel
end GlobalTheory.CompanionTheory.RgCOBlock.LeviBd
