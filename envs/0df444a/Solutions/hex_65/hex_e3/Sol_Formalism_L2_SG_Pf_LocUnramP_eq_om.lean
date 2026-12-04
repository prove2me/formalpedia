-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocUnramP.eq_om
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:08:05.517496+00:00
-- url     : https://prove2.me/submissions/1ccac110-70fd-4fac-be9f-ce680674f6fd

import Mathlib
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_7b.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUnram
import Theorems.hex_33.hex_02.Thm_Formalism_L2_SG_Pf_LocUnramP_indep_om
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
variable (θ : D.host.E) (c tr nm : 𝓞 D.host.F)
namespace Formalism.L2.SG.Pf.LocUnramP
theorem _root_.solution (hne : (D.s.atP p).cj ((D.s.atP p).ιE θ) ≠ (D.s.atP p).ιE θ) (a b a' b' : (D.s.atP p).Fp)
    (h : algebraMap (D.s.atP p).Fp (D.s.atP p).Ep a + algebraMap (D.s.atP p).Fp (D.s.atP p).Ep b * (D.s.atP p).ιE θ =
      algebraMap (D.s.atP p).Fp (D.s.atP p).Ep a' + algebraMap (D.s.atP p).Fp (D.s.atP p).Ep b' * (D.s.atP p).ιE θ) :
    a = a' ∧ b = b' := by
  have hi := (LinearIndependent.pair_iff.1 (indep_om p θ hne)) (a - a') (b - b') (by
    rw [Algebra.smul_def, Algebra.smul_def, mul_one, map_sub, map_sub]
    linear_combination h)
  exact ⟨sub_eq_zero.1 hi.1, sub_eq_zero.1 hi.2⟩
end Formalism.L2.SG.Pf.LocUnramP
