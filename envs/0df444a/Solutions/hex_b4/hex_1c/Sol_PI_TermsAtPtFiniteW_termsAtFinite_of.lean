-- Prove2me | solution 1 for PI.TermsAtPtFiniteW.termsAtFinite_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:38:58.938795+00:00
-- url     : https://prove2.me/submissions/9cbd9795-efb6-4309-9010-931c770a2167

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_a3.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_Development
import Theorems.hex_71.hex_e9.Thm_PI_TermsAtPtFiniteW_atPt_set_eq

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
theorem _root_.solution (hR : ZhatReduce) (hF : FixedZhatFinite) (D : D7) (u u' : D.what₂.Word) :
    TermsAtFinite D u u' := by
  intro hsig F0 Λ hΛ w
  obtain ⟨Zs, hZs, hred⟩ := hR D u u' hsig F0 Λ hΛ w
  rw [atPt_set_eq]
  refine (hZs.biUnion fun Z _ => hF D u u' hsig F0 Λ hΛ Z).subset ?_
  rintro t ⟨x, hx, rfl⟩
  obtain ⟨y, hxy, hG, hZ⟩ := hred x hx
  exact Set.mem_biUnion hZ ⟨y, ⟨hG, rfl⟩, hxy.symm⟩
end PI.TermsAtPtFiniteW
