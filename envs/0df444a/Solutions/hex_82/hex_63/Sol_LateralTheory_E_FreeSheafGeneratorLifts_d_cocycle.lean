-- Prove2me | solution 1 for LateralTheory.E.FreeSheafGeneratorLifts.d_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:27:53.614591+00:00
-- url     : https://prove2.me/submissions/fe378369-bd75-40a0-8272-94d631d29ce8

import Definitions.hex_3a.hex_84.Def_Development_EtaleCohomology_EtaleSheaves_LeafHAWBounds
import Definitions.hex_4d.hex_57.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupLeibnizOfPairing
import Definitions.hex_2d.hex_6e.Def_Development_EtaleCohomology_EtaleSheaves_WeightBoundsExistence
import Theorems.hex_79.hex_a3.Thm_LateralTheory_EtaleFoundations_AWLeib_ev_delta_bd
import Theorems.hex_e3.hex_e5.Thm_LateralTheory_KummerTheory_AW_ev_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.KummerTheory.AW LateralTheory.EtaleFoundations.AWLeib LateralTheory.E.LeafHtpyAWPf
open LateralTheory LateralTheory.E LateralTheory.E.FreeSheafGeneratorLifts
namespace LateralTheory.E.FreeSheafGeneratorLifts
theorem _root_.solution {R : Type} [CommRing R] {E : Spc} {I : Cx R} {n : ℤ} (α : Cocycle ((chains R).obj E) I n) (p : ℕ)
    (s s' : ℤ) (hs : -(p : ℤ) + n = s) (hs' : -(p : ℤ) + (n + 1) = s') (U : Scheme.{0}) (y : Sx E p U) :
    Sec.map (I.d s s') (ev α.1 p s hs U y) =
      -((n + 1).negOnePow • bd (fun q z => if hh : -(q : ℤ) + n = s' then ev α.1 q s' hh U z else 0) p y) := by
  have h0 := ev_delta_bd rfl α.1 p s s' hs hs' U y
  rw [(Cocycle.mem_iff n (n + 1) rfl α.1).1 α.2] at h0
  have hz : ev (0 : Cochain ((chains R).obj E) I (n + 1)) p s' hs' U y = 0 := by
    rw [ev_eq, Cochain.zero_v, Limits.comp_zero]; rfl
  rw [hz] at h0
  exact eq_neg_of_add_eq_zero_left h0.symm
end LateralTheory.E.FreeSheafGeneratorLifts
