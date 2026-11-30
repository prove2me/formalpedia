-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.finalNum_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:27:36.817235+00:00
-- url     : https://prove2.me/submissions/9f047813-fed0-4406-af98-4586b6bea9b3

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
import Theorems.hex_e5.hex_50.Thm_Formalism_MainNotions_WachCoordinates_kdOf_thin
import Theorems.hex_d7.hex_48.Thm_Formalism_MainNotions_WachCoordinates_G_le_gPar
import Theorems.hex_b1.hex_fc.Thm_Formalism_MainNotions_WachCoordinates_S_le_gPar
import Theorems.hex_61.hex_6b.Thm_P2M_Formalism_MainNotions_WachCoordinates___le_gPar_40d7990ada73
import Theorems.hex_b8.hex_7b.Thm_Formalism_MainNotions_WachCoordinates_sigOK_of
import Theorems.hex_ec.hex_3d.Thm_Formalism_MainNotions_WachCoordinates_kapOK_arc
import Theorems.hex_c4.hex_ea.Thm_Formalism_MainNotions_WachCoordinates_two_thick
import Theorems.hex_62.hex_f1.Thm_Formalism_MainNotions_WachCoordinates_textWord_of
import Theorems.hex_bf.hex_99.Thm_Formalism_MainNotions_WachCoordinates_size_of_sizesOK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates
open Formalism.ExponentWindows (Kind)
namespace Formalism.MainNotions.WachCoordinates
theorem _root_.solution (l : ℕ) (hl : 3 ≤ l) (n : ℕ) [NeZero n] (j Gp S η h : ℕ) (ty : ZMod n → LT)
    (cuts : Finset (ZMod n)) (arcLen : ZMod n → ℕ) (H₁ H₂ : ZMod n → ℕ)
    (hC : CutsOK n j ty cuts arcLen) (hgh : gPar Gp S η ≤ h) (hS : SizesOK (gPar Gp S η) S h ty)
    (hT : ThickLe2 ty cuts arcLen)
    (hW : WordOK l (initialExponentBound l n j (gPar Gp S η) h H₁ H₂ cuts arcLen) ty cuts arcLen) :
    Formalism.ExponentWindows.E.FinalNum l (cutsOf hC) (kdOf ty) (bbOf ty) j (gPar Gp S η) Gp S η h
      (sigPar l (gPar Gp S η) h j) (rrPar l n H₁ H₂ cuts)
      (kapPar l (gPar Gp S η) h (ellMax cuts arcLen)) (ellMax cuts arcLen) where
  G_le_g := G_le_gPar _ _ _
  S_le_g := S_le_gPar _ _ _
  η_le_g := η_le_gPar _ _ _
  g_le_h := hgh
  g_lt_b := fun i hi => (size_of_sizesOK hS i hi).1
  b_le_h := fun i hi => (size_of_sizesOK hS i hi).2
  one_le_j := hC.2.1
  thin_after := fun c hc k h1 h2 => kdOf_thin.2 (hC.2.2.2.2 c hc k h1 h2)
  j_le_ell := fun c hc => hC.2.2.2.1 c hc
  ell_le := fun c hc => Finset.le_sup (f := arcLen) hc
  word := fun c hc => textWord_of l _ hT hW c hc
  sigOK := sigOK_of l _ h j hl
  kapOK := fun c hc => by
    obtain ⟨t₀, t₁, ht⟩ := two_thick (hT c hc)
    exact kapOK_arc l (gPar Gp S η) Gp S η h (arcLen c) (ellMax cuts arcLen) (G_le_gPar _ _ _)
      (S_le_gPar _ _ _) (η_le_gPar _ _ _) hgh _ _
      (fun s hs => (size_of_sizesOK hS _ hs).2) (Finset.le_sup (f := arcLen) hc) t₀ t₁ ht
end Formalism.MainNotions.WachCoordinates
