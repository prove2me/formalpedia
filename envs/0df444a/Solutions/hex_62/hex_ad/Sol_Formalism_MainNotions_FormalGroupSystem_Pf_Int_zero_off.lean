-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.Int_zero_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:59:52.383013+00:00
-- url     : https://prove2.me/submissions/e86b78f9-95f8-4ae3-85ad-cd6e84058541

import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {j : ℕ} {F : X.Fm j} (hF : F ∈ X.Int j) (c : X.Lv.comp j) (L : (X.Pj j).Tup)
    (hL : ¬ (X.Pj j).IsLatTup L) : F c L = 0 := by
  have h1 : F c ∈ (X.Lv.lev j c).M := hF c (Set.mem_univ c)
  unfold Level.M Level.funMod at h1
  have h2 : F c ∈ (⨅ (L : (X.Pj j).Tup) (_ : ¬ (X.Pj j).IsLatTup L),
      LinearMap.ker (LinearMap.proj (R := X.G.O) (φ := fun _ : (X.Pj j).Tup => (X.Pj j).Xsp) L)) := h1.1.2
  rw [Submodule.mem_iInf] at h2
  have h3 := h2 L
  rw [Submodule.mem_iInf] at h3
  exact h3 hL
end Formalism.MainNotions.FormalGroupSystem.Pf
