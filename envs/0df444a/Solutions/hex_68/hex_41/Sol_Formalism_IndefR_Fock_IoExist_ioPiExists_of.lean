-- Prove2me | solution 1 for Formalism.IndefR.Fock.IoExist.ioPiExists_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:10:13.143424+00:00
-- url     : https://prove2.me/submissions/e560b917-ee2b-493c-91e2-79e43c92fb12

import Definitions.hex_bc.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealKVCompatU
import Definitions.hex_1f.hex_45.Def_Formalism_LocalToGlobal_IndefiniteReal_FockModel2
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_3f.hex_c4.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist
import Theorems.hex_39.hex_b2.Thm_Formalism_IndefR_Fock_IoExist_delta_ne_zero
import Theorems.hex_47.hex_dd.Thm_Formalism_IndefR_Fock_IoExist_piAct_diag_delta
import Theorems.hex_9c.hex_58.Thm_Formalism_IndefR_Fock_IoExist_piAct_unip_delta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.IndefR.Links
  Formalism.IndefR.WeilFull Formalism.IndefR.Fock.Exist Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.IoExist
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fock.IoExist
theorem _root_.solution (h : IoPiFromHW D) : IoPiExists D := by
  intro θ V W S' M c BV p a e ap am hθ hV ha hW hBV hc hM hcw
  have hp : ∀ τ, p τ ≤ W.rank := fun τ => (hM τ).2.1
  have hap : ∀ τ, Antitone (ap τ) := fun τ => (hM τ).2.2.1
  have ham : ∀ τ, Antitone (am τ) := fun τ => (hM τ).2.2.2.1
  have hap0 : ∀ τ i, p τ ≤ i → ap τ i = 0 := fun τ => (hM τ).2.2.2.2.1
  have ham0 : ∀ τ b, W.rank - p τ ≤ b → am τ b = 0 := fun τ => (hM τ).2.2.2.2.2.1
  have hcard := fun τ => (hM τ).2.2.2.2.2.2.1
  exact h θ V W M c BV p a e ap am _ hθ hV ha hW hBV hc hM hcw (delta_ne_zero p ap am hp hap ham hcard)
    (fun t₁ t₂ t h1 h2 h3 => piAct_diag_delta p hp a e t₁ t₂ t h1 h2 h3 ap am hap ham hap0 ham0 hcard)
    (fun u₁ u₂ u hu₁ hu₂ hu => piAct_unip_delta p hp a e u₁ u₂ u hu₁ hu₂ hu ap am hap ham hcard)
end Formalism.IndefR.Fock.IoExist
