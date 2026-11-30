-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Cons.kaSmall_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:50:43.96595+00:00
-- url     : https://prove2.me/submissions/d6a18def-a49d-4945-9d40-376d1de65b2d

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_6a.hex_9c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_LiftErrorLocal
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_6c.hex_b2.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_KaSmallNonpos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Cons
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions
namespace Formalism.MainNotions.DIV.Cons
theorem _root_.solution (D : D7) (hK : DV.KapDef D) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (τ : D.what₂.Tau)
    (c : Fin (D.R.sigW j).2) : D.what₂.kaSmall j τ c ≤ 0 := by
  have hs : (D.R.sigW j).2 = D.R.m - j := rfl
  have hc := c.2
  have h0 : 0 < (D.R.sigW j).2 := by omega
  have h3 := kaSmall_anti D hK h1 h2 τ
    (show (⟨0, h0⟩ : Fin (D.R.sigW j).2) ≤ c from Fin.le_def.2 (Nat.zero_le _))
  have hq := (hK j h1 h2 τ).2 ⟨0, h0⟩
  suffices hsuf : (D.what₂.kaSmall j τ ⟨0, h0⟩ : ℚ) ≤ 0 by
    have h4 : D.what₂.kaSmall j τ ⟨0, h0⟩ ≤ 0 := by exact_mod_cast hsuf
    exact le_trans h3 h4
  rw [hq]
  show -DV.aMinusQ D j τ 0 ≤ 0
  have hj : j < D.R.m := by omega
  have hj1 : j - 1 < D.R.m := by omega
  have g : ((D.R.t : ℚ) + 3) / 2 ≤ (D.hc τ).b ⟨j + 0, by omega⟩ - (D.hc τ).e ⟨j - 1, hj1⟩ := by
    have g3 := (D.hc τ).gap_eb ⟨j - 1, hj1⟩ (by show j - 1 + 1 < D.R.m; omega)
    have e3 : (⟨j + 0, by omega⟩ : Fin D.R.m) = ⟨j - 1 + 1, by omega⟩ :=
      Fin.ext (by show j + 0 = j - 1 + 1; omega)
    rw [e3]
    exact g3
  have he : DV.eQ D j τ = (D.hc τ).e ⟨j - 1, hj1⟩ := by
    unfold DV.eQ
    rw [dif_pos ⟨h1, h2⟩]
  have hpos : DV.aMinusQ D j τ 0 =
      (D.hc τ).b ⟨j + 0, by omega⟩ - (D.hc τ).e ⟨j - 1, hj1⟩ - ((D.R.t : ℚ) + 1) / 2 := by
    unfold DV.aMinusQ
    rw [dif_pos (show j + 0 < D.R.m by omega), he]
    push_cast
    ring
  rw [hpos]
  linarith
end Formalism.MainNotions.DIV.Cons
