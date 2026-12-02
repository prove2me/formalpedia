-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.mem_atL_iff_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:41:20.851776+00:00
-- url     : https://prove2.me/submissions/e0f3328c-8a57-4066-a31f-1a63843c1f48

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_2a.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StandardLattice
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Theorems.hex_a7.hex_ef.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_natCast_mem_Ml
import Theorems.hex_a8.hex_8c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_mem_atL_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_47.hex_9a.Thm_UpperTheory_Reformulated_B_StandardLattice_mem_atL_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB
open NumberField
open scoped Matrix
variable (l : ℕ) [hl : Fact l.Prime]
variable (K : Type) [Field K] [NumberField K]
variable {l K}
variable (l K)
variable (V : Type) [AddCommGroup V] [Module K V]
attribute [local instance] rlModule
variable {V} [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB
theorem _root_.solution {L : Submodule (𝓞 K) V} {x : V} :
    x ∈ atL l K L ↔ ∃ s : ℕ, ¬ l ∣ s ∧ s • x ∈ L := by
  rw [mem_atL_iff]
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨z, hz, rfl⟩ := (mem_Ml_iff _).1 hs
    have e0 : algebraMap ℤ (𝓞 K) z • x = z • x := by
      rw [algebraMap_int_eq, eq_intCast, Int.cast_smul_eq_zsmul]
    rw [e0] at hx
    refine ⟨z.natAbs, fun h => hz (Int.natCast_dvd.2 h), ?_⟩
    rcases Int.natAbs_eq z with h | h
    · have e : z.natAbs • x = z • x := by
        conv_rhs => rw [h]
        rw [natCast_zsmul]
      rwa [e]
    · have e : z.natAbs • x = -(z • x) := by
        conv_rhs => rw [h]
        rw [neg_zsmul, natCast_zsmul, neg_neg]
      rw [e]
      exact L.neg_mem hx
  · rintro ⟨s, hs, hx⟩
    refine ⟨(s : 𝓞 K), natCast_mem_Ml hs, ?_⟩
    rwa [Nat.cast_smul_eq_nsmul]
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB
