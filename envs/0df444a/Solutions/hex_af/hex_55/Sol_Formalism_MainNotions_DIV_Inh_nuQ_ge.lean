-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.nuQ_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:00:28.801392+00:00
-- url     : https://prove2.me/submissions/4ca1ae02-a074-45b0-bf7d-dccd1f0be87b

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_27.hex_e9.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitPlaces
import Theorems.hex_b9.hex_8a.Thm_Formalism_MainNotions_DIV_Inh_nu_div_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau)
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (i r : ℕ) (hi : i < D.R.m) (hk : D.R.k ≤ r) (hrN : r < D.R.N i) :
    nuQ D u τ i r = nuE D τ i - nuE D τ ((r - D.R.k) / (D.R.t + 1)) -
      ((i : ℚ) - (((r - D.R.k) / (D.R.t + 1) : ℕ) : ℚ)) * ((D.R.t : ℚ) + 1) := by
  have ha : (r - D.R.k) / (D.R.t + 1) < i := (nu_div_lt D i r hrN).resolve_right (not_lt.2 hk)
  have ham : (r - D.R.k) / (D.R.t + 1) < D.R.m := lt_trans ha hi
  have hdm : (D.R.t + 1) * ((r - D.R.k) / (D.R.t + 1)) + (r - D.R.k) % (D.R.t + 1) = r - D.R.k := Nat.div_add_mod _ _
  have hr : (r : ℚ) = (D.R.k : ℚ) + ((D.R.t : ℚ) + 1) * (((r - D.R.k) / (D.R.t + 1) : ℕ) : ℚ) +
      (((r - D.R.k) % (D.R.t + 1) : ℕ) : ℚ) := by
    have : r = D.R.k + ((D.R.t + 1) * ((r - D.R.k) / (D.R.t + 1)) + (r - D.R.k) % (D.R.t + 1)) := by omega
    have h2 : (r : ℚ) = ((D.R.k + ((D.R.t + 1) * ((r - D.R.k) / (D.R.t + 1)) + (r - D.R.k) % (D.R.t + 1)) : ℕ) : ℚ) :=
      congrArg (Nat.cast : ℕ → ℚ) this
    rw [h2]
    push_cast
    ring
  have he : nuE D τ ((r - D.R.k) / (D.R.t + 1)) = (D.hcW u τ).e ⟨(r - D.R.k) / (D.R.t + 1), ham⟩ := by
    unfold nuE
    rw [dif_pos ham, D.hcW_e u τ]
  unfold nuQ DV.srcPar Ranks.N
  rw [dif_neg (not_lt.2 hk), dif_pos ham, he]
  generalize (D.hcW u τ).e ⟨(r - D.R.k) / (D.R.t + 1), ham⟩ = E at *
  push_cast
  rw [hr]
  ring
end Formalism.MainNotions.DIV.Inh
