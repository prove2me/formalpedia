-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.R6.congruence_prime_different
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:27:01.637602+00:00
-- url     : https://prove2.me/submissions/c385445c-f563-4e3b-92f5-12ca2056f6e9

import Mathlib
import Definitions.hex_7b.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowers
import Definitions.hex_2e.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresInt
import Definitions.hex_16.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowersEqInv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_88.hex_d0.Thm_Formalism_L2_SG_SplitPrimeNormLemmas_IntG_coprime_gi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal Formalism.L2.SG.Pf.Cnt IsDedekindDomain
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.CntFormula.R6
theorem _root_.solution : GDiffPrime := by
  intro D P hP
  haveI := P.isPrime
  have hg : ((D.host.g 0 : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal ∨ ((D.host.g 1 : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal := by
    apply P.isPrime.mem_or_mem
    unfold gS at hP
    exact_mod_cast hP
  have key : ∀ i : Fin 2, ((D.host.g i : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal → ∃ s ∈ JdS D, s ∉ P.asIdeal := by
    intro i hi
    set n := Ideal.absNorm (differentIdeal ℤ (𝓞 D.host.F))
    refine ⟨algebraMap (𝓞 D.host.F) (𝓞 D.host.E) (n : 𝓞 D.host.F), ?_, ?_⟩
    · exact Ideal.mem_map_of_mem _ (Ideal.absNorm_mem _)
    · intro hn
      rw [map_natCast] at hn
      have hc := (Formalism.L2.SG.SplitPrimeNormLemmas.IntG.coprime_gi (D := D) i).cast (R := 𝓞 D.host.E)
      obtain ⟨a, b, hab⟩ := hc
      have h1 : (1 : 𝓞 D.host.E) ∈ P.asIdeal := by
        rw [← hab]
        exact Submodule.add_mem _ (Ideal.mul_mem_left _ _ hn) (Ideal.mul_mem_left _ _ hi)
      exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  rcases hg with h | h
  · exact key 0 h
  · exact key 1 h
end PI.UnitaryGroupMassFormula.CntFormula.R6
