-- Prove2me | solution 1 for Formalism.MainNotions.G.GramWindowAlt.restWin_of_lvl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T13:06:16.231022+00:00
-- url     : https://prove2.me/submissions/ff3edd5c-1f0f-4395-ba77-9ed223db23c3

import Definitions.hex_2f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_LvlDef
import Definitions.hex_ee.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ClosedOfMinimalVector
import Definitions.hex_26.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_FockKSmulRight
import Definitions.hex_9a.hex_20.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_RestWinOfLvl
import Theorems.hex_3c.hex_7f.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_gB_blockOK
import Theorems.hex_8d.hex_b5.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_gB_deg_le
import Theorems.hex_a9.hex_36.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_winA_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.MainNotions.G.SymmetricFormBlocks
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
variable {C0 CE1 CE2 X}
namespace Formalism.MainNotions.G.GramWindowAlt
theorem _root_.solution {CYb Cde Ck CD Cb Cc : ℝ} (hCYb : 1 ≤ CYb) (hCE1 : 0 ≤ CE1) (hCE2 : 0 ≤ CE2)
    (hH : flipOneThree.HI C0 CYb Cde Ck CD Cb Cc X) (CM : ℝ) (hL : WinLvl) (hN : RestWinNum C0 CE1 CE2 X CM)
    (haw : X.L.a ∈ X.winA) :
    RestWin C0 CE1 CE2 X CM := by
  classical
  haveI : NeZero X.r := ⟨X.hm⟩
  intro dl hdl aTop haTop x hx n₁ e he hli horth hdiag
  have haTop' : aTop ∈ Fintype.piFinset (fun _ : Fin X.s => X.winA) := by
    unfold cbox at haTop
    exact (Finset.mem_filter.mp haTop).1
  unfold idx at hx
  rw [Finset.mem_sigma] at hx
  have hK : Kept X.p X.r (X.S C0 CE1 CE2) aTop x.fst :=
    (mem_keptSet _ _ _ _ _).mp (Finset.mem_filter.mp hx.1).1
  have hlv : x.snd ∈ levels (gB C0 CE1 CE2 X aTop 0 x.fst) := hx.2
  unfold levels at hlv
  have hLOK : (gB C0 CE1 CE2 X aTop 0 x.fst).LevelOK x.snd.1 x.snd.2 :=
    (Finset.mem_filter.mp hlv).2
  have hJ : JN (gB C0 CE1 CE2 X aTop 0 x.fst) x.snd.2 ≤ (X.S C0 CE1 CE2).bPlus :=
    le_trans (min_le_right _ _) (Nat.sub_le _ _)
  obtain ⟨hob, hYD, h, hWh, hJh, hineq⟩ := hN aTop haTop' x.fst hK _ hJ
  obtain ⟨hA1, hdeg, hB, hz, -⟩ :=
    gB_deg_le C0 CE1 CE2 X hCYb hCE1 hCE2 hH aTop haTop' X.L.a haw x.fst hK
  have hW : 0 < X.winA.card := Finset.card_pos.mpr ⟨_, haw⟩
  have hk : 0 ≤ ⌊X.L.Y * D1r C0 CE1 CE2 X CM⌋ := Int.floor_nonneg.mpr hYD
  have hmain := hL X.p (2 * X.s + 1) X.r (gB C0 CE1 CE2 X aTop 0 x.fst) (gB_blockOK _ _ _ _ _ _ _)
    x.snd.1 x.snd.2 hLOK (aBig X) hA1 hdeg hB hz n₁ e he hli horth ⌊D1r C0 CE1 CE2 X CM⌋ hdiag
    (X.L.a - x.fst.oPlus) X.winA.card h _ hk hW hWh hJh
  have hbe : ∀ (aPlus z : ℕ), aPlus - x.fst.oPlus = z →
      bejj (r := X.r) X.p (gB C0 CE1 CE2 X aTop aPlus x.fst) x.snd.1 x.snd.2 =
        bejj (r := X.r) X.p (setZ (gB C0 CE1 CE2 X aTop 0 x.fst) z) x.snd.1 x.snd.2 := by
    rintro aPlus z rfl
    rfl
  rw [winA_sum]
  refine le_trans (le_of_eq (Finset.sum_congr rfl (fun i _ => ?_))) (le_trans hmain ?_)
  · rw [hbe (X.L.a + i) (X.L.a - x.fst.oPlus + i) (by omega)]
    rfl
  · rw [mul_comm (5 / X.L.Y)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left hineq (Nat.cast_nonneg _)
end Formalism.MainNotions.G.GramWindowAlt
