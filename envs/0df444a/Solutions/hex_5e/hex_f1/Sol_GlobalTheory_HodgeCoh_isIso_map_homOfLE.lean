-- Prove2me | solution 1 for GlobalTheory.HodgeCoh.isIso_map_homOfLE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:40:00.767845+00:00
-- url     : https://prove2.me/submissions/c0545e80-7f56-461c-ad03-334985fdd20f

import Mathlib
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SheafLES.map_id



set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HodgeCoh GlobalTheory.CechDR
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh
namespace GlobalTheory.HodgeCoh
theorem _root_.solution {X : Scheme.{0}} {A B : X.Opens} (h : A ≤ B) (e : A = B) :
    IsIso (X.presheaf.map (homOfLE h).op) := by
  subst e
  have : homOfLE h = 𝟙 A := rfl
  rw [this, op_id, X.presheaf.map_id]
  infer_instance
end GlobalTheory.HodgeCoh
