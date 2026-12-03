-- Prove2me | solution 1 for GlobalTheory.EtC.GmStep.FinSH.sh_of_finite_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T00:30:15.484371+00:00
-- url     : https://prove2.me/submissions/e8c67d51-8526-4882-a579-39210cdf1fe5

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_a9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAlgebraStrictlyHenselianInduction
import Theorems.hex_f4.hex_22.Thm_GlobalTheory_henselianLocalRing_of_finite
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC GlobalTheory.EtC.GmStep
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GmStep GlobalTheory.EtC.GmStep.FinSH
open IsLocalRing
namespace GlobalTheory.EtC.GmStep.FinSH
theorem _root_.solution (A T : Type) [CommRing A] [CommRing T] [Algebra A T] (hA : SH A)
    [Module.Finite A T] [IsLocalRing T] : SH T := by
  obtain ⟨hH, hk⟩ := hA
  refine ⟨GlobalTheory.henselianLocalRing_of_finite A T, ?_⟩
  have hc : (maximalIdeal T).comap (algebraMap A T) = maximalIdeal A :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (maximalIdeal T))
  haveI : IsLocalHom (algebraMap A T) := by
    refine ⟨fun a ha => ?_⟩
    by_contra hna
    have : a ∈ (maximalIdeal T).comap (algebraMap A T) := by rw [hc]; exact hna
    exact (maximalIdeal T).ne_top_iff_one.1 (maximalIdeal.isMaximal T).ne_top
      (by simpa using Ideal.mul_mem_left _ (↑ha.unit⁻¹ : T) (show algebraMap A T a ∈ maximalIdeal T from this))
  haveI : Algebra.IsIntegral (ResidueField A) (ResidueField T) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨t', rfl⟩ := residue_surjective x
    have h1 : IsIntegral A (residue T t') :=
      (Algebra.IsIntegral.isIntegral (R := A) t').map (IsScalarTower.toAlgHom A T (ResidueField T))
    exact h1.tower_top
  exact Algebra.IsAlgebraic.isSepClosed (F := ResidueField A)
end GlobalTheory.EtC.GmStep.FinSH
