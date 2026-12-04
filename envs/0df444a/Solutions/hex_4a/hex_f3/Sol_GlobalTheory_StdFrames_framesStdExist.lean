-- Prove2me | solution 1 for GlobalTheory.StdFrames.framesStdExist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:58:40.130635+00:00
-- url     : https://prove2.me/submissions/852e661f-b26d-4a33-a82b-c54470a9f876

import Mathlib
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_94.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompChainSpaceDefiniteAddNormalFrame
import Theorems.hex_fc.hex_c6.Thm_GlobalTheory_StdFrames_exists_idem_div
import Theorems.hex_14.hex_ed.Thm_GlobalTheory_StdFrames_exists_frame_Y
import Theorems.hex_bc.hex_1e.Thm_GlobalTheory_StdFrames_exists_frame_top
import Theorems.hex_36.hex_1d.Thm_GlobalTheory_StdFrames_exists_frame_std
import Theorems.hex_52.hex_0a.Thm_GlobalTheory_StdFrames_exists_frame_ortho
import Theorems.hex_3a.hex_dc.Thm_GlobalTheory_StdFrames_exists_inertPlace_seesawW_scalar_frame
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
open scoped TensorProduct
open GlobalTheory GlobalTheory.StdFrames
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices GlobalTheory.IdemSupport Formalism.IndefR.Datum Formalism.L2.NTheta GlobalTheory.NormSum.AdLattice Formalism.L2.Herm
variable {D : D7}
namespace GlobalTheory.StdFrames
theorem _root_.solution : FramesStdExist := by
  intro D T L hP hQ γ E Ev z _
  obtain ⟨βX, hX, hX'⟩ := exists_frame_std D.sp.X'
  have hY : ∀ j, ∃ β Λ, (j < D.R.m → IsSDFrame (Yc D j) β Λ (D.host.g 0 * D.host.g 1) ∧
      (IsAuxiliaryHeckeCharacter D (min j D.R.m) (E _) (Ev _) (z _) → ShapeY L (min j D.R.m) (γ _) (E _) (Ev _) (z _) β)) ∧
      (D.R.m ≤ j → TopTie (min j D.R.m) β Λ βX) := by
    intro j
    by_cases hj : j < D.R.m
    · obtain ⟨β, Λ, h⟩ := exists_frame_Y L hQ (min_lt_of_left_lt hj : min j D.R.m < D.R.m) (γ _) (E _) (Ev _) (z _)
      exact ⟨β, Λ, fun _ => h, fun h => absurd hj (not_lt.2 h)⟩
    · obtain ⟨β, Λ, h⟩ := exists_frame_top (min_eq_right (not_lt.1 hj)) βX
      exact ⟨β, Λ, fun h => absurd h hj, fun _ => h⟩
  choose βY ΛY hY hY' using hY
  have hm : 0 < D.R.m := lt_of_lt_of_le two_pos D.R.two_le_m
  choose βV hV hV' hV'' using fun i : Fin D.R.m => exists_frame_ortho (Vc D i) (D.sp.Vneg ((i : ℕ) + 1)) (by
    rw [D.sp.V_rank _ (Nat.le_add_left _ _) i.2]
    exact D.sp.V_std _ (Nat.le_add_left _ _) i.2)
  choose βW hW hW' using fun i : Fin D.R.m => exists_inertPlace_seesawW_scalar_frame L.Pg
    (fun P h => ((hP P).1 h).elim fun _ hl => exists_idem_div _ hl) (Nat.le_add_left 1 i) i.2
    (Nat.zero_min D.R.m) (hY 0 hm).1
  exact ⟨{ L with
      ΛY := ΛY, ΛX := _, ΛV := fun i => crdLat _ (Vc D i).L0, ΛW := fun i => crdLat _ (Wc D i).L0,
      βY := βY, βX := βX, βV := βV, βW := βW },
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨fun j hj => (hY j hj).1, hX, hV, hW⟩,
    fun j hj => (hY j hj).2, hY', hX', fun i => ⟨hV' i, hV'' i⟩, hW'⟩
end GlobalTheory.StdFrames
