-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocCP.locDualC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:21:26.255724+00:00
-- url     : https://prove2.me/submissions/2de1aa38-f547-4ad8-86df-0dbef9d7c4e2

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_b3.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMoreMore
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Theorems.hex_ff.hex_a9.Thm_Formalism_L2_SG_Pf_LocCP_not_both
import Theorems.hex_c4.hex_e4.Thm_UpperTheory_Reformulated_B_Qf52_not_both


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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocCP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel MeasureTheory
attribute [local instance] factRes
namespace Formalism.L2.SG.Pf.LocCP
theorem _root_.solution (hG : LocDualGenC) (hU : LocUnramC) (hP : PinHostC) : LocDualC := by
  intro D hT p
  have hred := reduced p
  have hun := hU D hT p
  obtain ⟨g1, g2, g3⟩ := hG D hT p
  by_cases hty : ∃ i : Fin 2, ((D.host.g i : ℕ) : 𝓞 D.host.F) ∈ p.asIdeal
  · obtain ⟨i, hi⟩ := hty
    obtain ⟨hirr, u, hu, hval⟩ := hP D hT p i hi
    have hd1 := g3 hred hun hirr
    have hdu := g2 1 u hu hd1
    rw [one_mul] at hdu
    refine ⟨(u : (D.s.atP p).Fp), fun h0 => ?_, hdu, ?_⟩
    · exact hu.ne_zero (Subtype.ext h0)
    · intro j hj
      have hji : j = i := by
        by_contra hne
        fin_cases i <;> fin_cases j
        · exact hne rfl
        · exact not_both D p hi hj
        · exact not_both D p hj hi
        · exact hne rfl
      subst hji; exact hval
  · push_neg at hty
    obtain ⟨δ, hδ, hd⟩ := g1 hred hun
    exact ⟨δ, hδ, hd, fun i hi => absurd hi (hty i)⟩
end Formalism.L2.SG.Pf.LocCP
