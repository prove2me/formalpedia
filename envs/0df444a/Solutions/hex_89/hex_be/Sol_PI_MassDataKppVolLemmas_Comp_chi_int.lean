-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.Comp_chi_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:37:16.039771+00:00
-- url     : https://prove2.me/submissions/7dd9bbac-b8e6-401c-ad58-42da669dc8de

import Mathlib
import Definitions.hex_08.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
import Definitions.hex_a7.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocBEOfNatCast
import Definitions.hex_6b.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CompPiVLocGSame
import Theorems.hex_33.hex_27.Thm_PI_MassDataKppVolLemmas_Comp_chi_same
import Theorems.hex_f0.hex_23.Thm_PI_MassDataKppVolLemmas_Comp_chi_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures NumberField IsDedekindDomain
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst)
namespace PI.MassDataKppVolLemmas
theorem _root_.solution (p : HeightOneSpectrum (𝓞 I.F)) : chi I p ∈ Formalism.UG.intAd I.F := by
  intro v
  by_cases h : v = p
  · subst h; show chi I v v ∈ _; rw [Comp_chi_same]; exact one_mem _
  · show chi I p v ∈ _; rw [Comp_chi_ne I p v h]; exact zero_mem _
end PI.MassDataKppVolLemmas
