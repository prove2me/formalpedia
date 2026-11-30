-- Prove2me | solution 1 for PI.TermsAtPtFiniteW.atPt_set_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:30:12.064896+00:00
-- url     : https://prove2.me/submissions/ece72899-2a01-4db9-a8fd-c0a226f900ef

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_a3.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_Development

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermsAtPtFiniteW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.TermsAtPtFiniteW
theorem _root_.solution (D : D7) (u u' : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) (w : Point D.host.E (D.R.rS + 1)) :
    {t : TermsOf D u' F0 Λ | AtPt Λ (lf D F0) (PD D Λ (lf D F0) u') t w} =
      mk Λ (lf D F0) (PD D Λ (lf D F0) u') '' AtSet D u u' F0 Λ w := by
  ext t
  constructor
  · rintro ⟨F', ⟨h, hmk⟩, hG, hc⟩
    exact ⟨⟨F', h⟩, ⟨hG, hc⟩, hmk⟩
  · rintro ⟨x, ⟨hG, hc⟩, rfl⟩
    exact ⟨x.1, ⟨x.2, rfl⟩, hG, hc⟩
end PI.TermsAtPtFiniteW
