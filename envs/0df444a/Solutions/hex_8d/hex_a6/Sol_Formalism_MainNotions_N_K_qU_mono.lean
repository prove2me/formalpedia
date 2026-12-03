-- Prove2me | solution 1 for Formalism.MainNotions.N.K.qU_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:39:03.457781+00:00
-- url     : https://prove2.me/submissions/30a704f6-e155-4955-910f-600363de50f3

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_5c.hex_d5.Def_Formalism_AdmissibleDesigns_HigherColumnInvariantsBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions Formalism.MainNotions.N
namespace Formalism.MainNotions.N.K
theorem _root_.solution {e : ℕ} {x y : ℕ∞} (h : x ≤ y) (hy : y ≠ ⊤) : qU e x ≤ qU e y := by
  unfold qU
  have h1 : x.toNat ≤ y.toNat := ENat.toNat_le_toNat h hy
  have h2 : (x.toNat : ℚ) ≤ y.toNat := by exact_mod_cast h1
  gcongr
end Formalism.MainNotions.N.K
