-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.Cii
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:55:29.366216+00:00
-- url     : https://prove2.me/submissions/d7620a6f-eacc-40ef-83bd-6935f53e9304

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_2b.hex_7a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_frac_of_place
import Theorems.hex_c0.hex_60.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGeK_mono
import Theorems.hex_56.hex_55.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_clExp_nonneg
import Theorems.hex_f7.hex_79.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_clExp_ge_al
import Theorems.hex_f8.hex_61.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGeK_cl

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
theorem _root_.solution (v : X.Pl) (m : ℕ → X.G.Kf) (hm : ∀ l ∈ Icc 1 X.mm, X.vEqK (m l) (X.vm v l)) (j : ℕ)
    (hj : j < X.mm) :
    (∀ l ≤ X.G.P.r, X.vGeK (X.cl v m (j + 1) l) 0) ∧
      X.vGeK (X.cl v m (j + 1) X.G.P.r) (X.alEven v) := by
  have hfr := frac_of_place X v
  constructor
  · intro l hl
    refine vGeK_mono X hfr ?_ (vGeK_cl X v m hm (j + 1) hj l)
    exact_mod_cast clExp_nonneg (X.std v) j l hl
  · refine vGeK_mono X hfr ?_ (vGeK_cl X v m hm (j + 1) hj X.G.P.r)
    exact_mod_cast clExp_ge_al (X.std v) j
end Formalism.MainNotions.FormalGroupSystem.Pf
