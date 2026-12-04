-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocUnramP.mem_OF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:00:22.816833+00:00
-- url     : https://prove2.me/submissions/6bf05a79-9a12-4cf5-aa2b-3ddf2b38eaca

import Mathlib
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_7b.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUnram
import Theorems.hex_f7.hex_32.Thm_Formalism_L2_SG_Pf_LocUnramP_star_eq_conjF
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocUnramP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.Pf.LocCP
attribute [local instance] Formalism.BasicNotions.Host.cmStar factRes
variable {D : D7} (p : PlF D)
namespace Formalism.L2.SG.Pf.LocUnramP
theorem _root_.solution (x : D.host.E) (hx : D.conjF x = x) (hi : IsIntegral ℤ x) :
    ∃ y : 𝓞 D.host.F, ((y : D.host.F) : D.host.E) = x := by
  obtain ⟨a, rfl⟩ := (D.sp.cm.fixed x).1 ((star_eq_conjF x).trans hx)
  have ha : IsIntegral ℤ a :=
    (isIntegral_algebraMap_iff (algebraMap (↥D.host.F) D.host.E).injective).1 hi
  exact ⟨⟨a, ha⟩, rfl⟩
end Formalism.L2.SG.Pf.LocUnramP
