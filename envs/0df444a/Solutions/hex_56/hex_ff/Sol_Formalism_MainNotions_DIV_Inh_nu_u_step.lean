-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.nu_u_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:50:54.81538+00:00
-- url     : https://prove2.me/submissions/e3d24388-5780-44ee-aef1-2facd26925aa

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_27.hex_e9.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitPlaces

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
theorem _root_.solution (r : ℕ) (h : r + 1 < D.R.k) :
    (D.hcW u τ).u ⟨r + 1, h⟩ + 1 ≤ (D.hcW u τ).u ⟨r, by omega⟩ := by
  have h1 : (D.hcW u τ).v ⟨r, by omega⟩ < (D.hcW u τ).u ⟨r, by omega⟩ := (D.hcW u τ).u_gt_v ⟨r, by omega⟩
  have h2 : (D.hcW u τ).u ⟨r + 1, h⟩ < (D.hcW u τ).v ⟨r, by omega⟩ := (D.hcW u τ).v_gt_u ⟨r, by omega⟩
  obtain ⟨z, hz⟩ := (D.hcW u τ).u_half ⟨r, by omega⟩
  obtain ⟨z', hz'⟩ := (D.hcW u τ).u_half ⟨r + 1, h⟩
  rw [hz] at h1
  rw [hz'] at h2
  rw [hz, hz']
  have h3 : (z' : ℚ) < z := by linarith
  have h4 : z' + 1 ≤ z := by exact_mod_cast h3
  have h5 : ((z' : ℚ) + 1) ≤ z := by exact_mod_cast h4
  linarith
end Formalism.MainNotions.DIV.Inh
