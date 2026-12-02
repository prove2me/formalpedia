-- Prove2me | solution 1 for Formalism.L2.Forms.TwPTiedS.sg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:00:03.044153+00:00
-- url     : https://prove2.me/submissions/abb76d67-822b-427a-be16-196b6c898394

import Definitions.hex_75.hex_a0.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSym
import Definitions.hex_98.hex_d0.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwP
import Definitions.hex_f8.hex_d0.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSymP
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Forms
variable {D : D7} {inQ : D.what₂.Tup → HeightOneSpectrum (𝓞 D.host.F) → Prop}
namespace Formalism.L2.Forms
namespace TwPTiedS
theorem _root_.solution {Tw : TwForms D} {T : Formalism.L2.Herm.TwChTied D inQ} {H : Formalism.L2.Herm.HermColsCh D} {J : Formalism.L2.Herm.TwChJointS T H}
    {F : ∀ u, FormsTiedSym D u (H.Ch u) (H.chOf u)} {W : TwFormsTiedS D Tw T J F} {Lv : SymmetricTwistedLevelData W} (P : TwPTiedS Lv)
    (u : D.what₂.Word) (μ : D.what₂.Tup) (hμ : μ ≠ D.what₂.mu0) :
    (Tw.fm u μ).sg = (D.fm u).sg := by
  funext τ

  have hw : ((Tw.fm u μ).sg τ).w = ((D.fm u).sg τ).w := by
    funext i
    have h1 := (P.val u μ hμ).sg τ i
    have h2 := (F u).valP.sg τ i
    exact_mod_cast h1.trans h2.symm
  revert hw
  generalize (Tw.fm u μ).sg τ = a
  generalize (D.fm u).sg τ = b
  intro hw
  cases a
  cases b
  cases hw
  rfl
end TwPTiedS
end Formalism.L2.Forms
