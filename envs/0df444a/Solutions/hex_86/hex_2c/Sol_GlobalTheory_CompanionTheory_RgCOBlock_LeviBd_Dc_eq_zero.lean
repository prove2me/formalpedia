-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgCOBlock.LeviBd.Dc_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:25:04.586732+00:00
-- url     : https://prove2.me/submissions/85ba19ee-59b1-41fa-b12c-0ca887b42f0c

import Mathlib
import Definitions.hex_53.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_Bdy
import Definitions.hex_4f.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_OrderedCreationCommutesPastLevi
import Definitions.hex_40.hex_de.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithTotalBoundary
import Theorems.hex_42.hex_ee.Thm_GlobalTheory_CompanionTheory_RgCOBlock_LeviBd_levi_bracket_sum_first
import Theorems.hex_3c.hex_52.Thm_GlobalTheory_CompanionTheory_RgCOBlock_LeviBd_levi_bracket_sum_second
import Theorems.hex_30.hex_15.Thm_GlobalTheory_CompanionTheory_RgCOBlock_LeviBd_levi_bracket_sum_third
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
variable {lev : Fin n → ℕ} {p q : Fin n}
namespace GlobalTheory.CompanionTheory.RgCOBlock.LeviBd
theorem _root_.solution (hm : Monotone lev) (hpq : lev p = lev q) {a b : Pos n} (ha : inU lev a) (hb : inU lev b) (m : Pos n) :
    Dc p q a b m = 0 := by
  rw [Dc, levi_bracket_sum_first, levi_bracket_sum_second hm hpq ha hb, levi_bracket_sum_third hm hpq ha hb]
  ring
end GlobalTheory.CompanionTheory.RgCOBlock.LeviBd
