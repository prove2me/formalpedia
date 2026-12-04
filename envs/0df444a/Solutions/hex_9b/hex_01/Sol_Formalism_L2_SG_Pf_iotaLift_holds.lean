-- Prove2me | solution 1 for Formalism.L2.SG.Pf.iotaLift_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:39:19.854152+00:00
-- url     : https://prove2.me/submissions/998eeabc-3ce6-4a18-9ab1-e26985efb06e

import Definitions.hex_69.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Corank
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
import Definitions.hex_19.hex_23.Def_Lemmata_GeneralBFactThirdForm_Imports
import Definitions.hex_ee.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ReHermitianCombinationNonpos
import Theorems.hex_91.hex_a1.Thm_Formalism_L2_SG_Pf_mem_of_forall_locP
import Theorems.hex_6d.hex_09.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_iotaLift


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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Corank
namespace Formalism.L2.SG.Pf
theorem _root_.solution (D : D7) (u u' : D.what₂.Word) : IotaLift D u u' := by
  intro F0 Λ hΛ x x' hx'
  obtain ⟨ξ, hξ⟩ := x.2.2.1
  have hU := hΛ.2.1.2.1
  have hFC := hΛ.2.1.2.2.2
  have hmem : x' ∈ Lrep Λ (lf D F0) ⊔ Ideal.span {((gS D : ℕ) : 𝓞 D.host.E)} • Λ := by
    refine mem_of_forall_locP (fun P => ?_)
    haveI := P.isPrime
    by_cases hgP : ((gS D : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal
    · obtain ⟨t, ht, l, hl, hlt⟩ :=
        PI.UnitaryGroupMassFormula.BetaLUniq.EigB.iotaLift hU hFC hξ P hgP x' hx'.1 hx'.2
      refine ⟨t, ht, ?_⟩
      have e : t • x' = l - (l - t • x') := by abel
      rw [e]
      exact sub_mem (Submodule.mem_sup_left hl) (Submodule.mem_sup_right hlt)
    · exact ⟨_, hgP, Submodule.mem_sup_right (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) hx'.1)⟩
  obtain ⟨l, hl, n, hn, hln⟩ := Submodule.mem_sup.1 hmem
  refine ⟨l, hl, ?_⟩
  have e : l - x' = -n := by rw [← hln]; abel
  rw [e]
  exact neg_mem (Submodule.mem_sup_left (Submodule.mem_sup_left hn))
end Formalism.L2.SG.Pf
