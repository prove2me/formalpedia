-- Prove2me | solution 1 for LocalConjugacy.Proof.LocalConjugacy.proP_fixed_point
-- status  : ACCEPTED   (prove)
-- author  : @burkh4rt
-- created : 2026-09-30T16:43:35.31999+00:00
-- url     : https://prove2.me/submissions/13512976-5df4-4f21-9563-36a48555b096

import Definitions.hex_9a.hex_ed.Def_LocalConjugacy_Groups
import Definitions.hex_f8.hex_a3.Def_LocalConjugacy_Cohomology
import Definitions.hex_47.hex_bf.Def_LocalConjugacy_Examples
import Definitions.hex_64.hex_bc.Def_LocalConjugacy_Proof_Definitions
import Definitions.hex_49.hex_04.Def_LocalConjugacy_Proof_Bridges
import Definitions.hex_e2.hex_f6.Def_LocalConjugacy_Proof_Counterexamples_Heisenberg
import Definitions.hex_23.hex_a6.Def_LocalConjugacy_Proof_Counterexamples_HeisenbergStructure
import Definitions.hex_e1.hex_0d.Def_LocalConjugacy_Proof_Counterexamples_HeisenbergSupersolvable
import Definitions.hex_15.hex_fc.Def_LocalConjugacy_Proof_ConcreteGroups
import Definitions.hex_e5.hex_cc.Def_LocalConjugacy_Targets
import Definitions.hex_bd.hex_e8.Def_LocalConjugacy_Proof_Compactness
import Definitions.hex_9b.hex_c3.Def_LocalConjugacy_Proof_ProfiniteSylow
import Definitions.hex_00.hex_4d.Def_LocalConjugacy_Proof_StructuralImages
import Definitions.hex_dd.hex_91.Def_LocalConjugacy_Proof_FiniteAbelianCohomology
import Definitions.hex_d4.hex_ca.Def_LocalConjugacy_Proof_AbelianComplement
import Definitions.hex_49.hex_2f.Def_LocalConjugacy_Proof_QuotientReduction
import Definitions.hex_f4.hex_48.Def_LocalConjugacy_Proof_Cohomology
import Definitions.hex_16.hex_76.Def_LocalConjugacy_Proof_InvariantRestriction
import Definitions.hex_5c.hex_d7.Def_LocalConjugacy_Proof_CocycleActions
import Definitions.hex_2e.hex_5c.Def_LocalConjugacy_Proof_CoprimeCohomology
import Definitions.hex_ed.hex_3a.Def_LocalConjugacy_Proof_CocycleDescent
import Definitions.hex_e1.hex_34.Def_LocalConjugacy_Proof_CocycleZorn
import Definitions.hex_7e.hex_49.Def_LocalConjugacy_Proof_CocycleProducts
import Definitions.hex_da.hex_c9.Def_LocalConjugacy_Proof_FiniteCoefficientSubgroup
import Definitions.hex_70.hex_36.Def_LocalConjugacy_Proof_CocycleInvarianceSubgroup
import Definitions.hex_c7.hex_14.Def_LocalConjugacy_Proof_CocycleInjectivity
import Definitions.hex_61.hex_1e.Def_LocalConjugacy_Proof_CocycleRebase
import Definitions.hex_b3.hex_f6.Def_LocalConjugacy_Proof_FiniteHall
import Definitions.hex_b4.hex_0a.Def_LocalConjugacy_Proof_SupersolvableStructure
import Definitions.hex_a7.hex_c6.Def_LocalConjugacy_Proof_ProfiniteHall
import Definitions.hex_b5.hex_4c.Def_LocalConjugacy_Proof_ActionProductTopology
import Definitions.hex_8f.hex_ae.Def_LocalConjugacy_Proof_HallCohomology
import Definitions.hex_62.hex_33.Def_LocalConjugacy_Proof_SupersolvableRestriction
import Definitions.hex_ed.hex_93.Def_LocalConjugacy_Proof_NilpotentCoefficients
import Definitions.hex_29.hex_19.Def_LocalConjugacy_Proof_NonabelianComplement
import Definitions.hex_3a.hex_b4.Def_LocalConjugacy_Proof_ComplementSupersolvable
import Definitions.hex_1f.hex_dc.Def_LocalConjugacy_Proof_Counterexamples_Quaternion
import Definitions.hex_a8.hex_de.Def_LocalConjugacy_Proof_QuaternionCohomology
import Definitions.hex_0a.hex_a4.Def_LocalConjugacy_Proof_QuaternionMatrices
import Definitions.hex_e9.hex_b2.Def_LocalConjugacy_Proof_QuaternionAction
import Definitions.hex_6e.hex_e8.Def_LocalConjugacy_Proof_QuaternionComplements

/-! Kernel-checked proof and its local helpers, retaining their original scopes. -/

section




namespace LocalConjugacy.Proof

namespace LocalConjugacy

/-- A pro-`p` group acting on a finite set with closed stabilizers has a
fixed point whenever the cardinality of the set is prime to `p`. -/
private theorem proP_fixed_point_preparedProof {G Ω : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulAction G Ω] [Finite Ω]
    {p : ℕ} [Fact p.Prime] (hG : IsProP p G)
    (hc : ∀ x : Ω, IsClosed (MulAction.stabilizer G x : Set G))
    (hcard : ¬ p ∣ Nat.card Ω) : ∃ x : Ω, ∀ g : G, g • x = x := by
  let ρ := MulAction.toPermHom G Ω
  have hk : IsClosed (ρ.ker : Set G) := by
    have he : (ρ.ker : Set G) = ⋂ x : Ω, (MulAction.stabilizer G x : Set G) := by
      ext g
      simp only [Set.mem_iInter, MulAction.mem_stabilizer_iff, MonoidHom.mem_ker]
      change ρ g = 1 ↔ ∀ x, g • x = x
      exact Equiv.ext_iff
    rw [he]
    exact isClosed_iInter hc
  let U : OpenNormalSubgroup G :=
    { toSubgroup := ρ.ker
      isOpen' := ρ.ker.isOpen_of_isClosed_of_finiteIndex hk }
  have hr : IsPGroup p ρ.range := (hG U).of_equiv (QuotientGroup.quotientKerEquivRange ρ)
  letI : MulAction ρ.range Ω := MulAction.compHom Ω ρ.range.subtype
  obtain ⟨x, hx⟩ := hr.nonempty_fixed_point_of_prime_not_dvd_card Ω hcard
  refine ⟨x, fun g => ?_⟩
  exact hx ⟨ρ g, ⟨g, rfl⟩⟩

end LocalConjugacy

end LocalConjugacy.Proof

end

universe u_1 u_2

theorem solution :
∀ {G : Type u_1} {Ω : Type u_2} [inst : Group.{u_1} G] [inst_1 : TopologicalSpace.{u_1} G]
  [@IsTopologicalGroup.{u_1} G inst_1 inst]
  [inst_3 : @MulAction.{u_1, u_2} G Ω (@DivInvMonoid.toMonoid.{u_1} G (@Group.toDivInvMonoid.{u_1} G inst))]
  [Finite.{u_2 + 1} Ω] {p : Nat} [Fact (Nat.Prime p)]
  (hG : @LocalConjugacy.Proof.LocalConjugacy.IsProP.{u_1} p G inst inst_1)
  (hc :
    ∀ (x : Ω),
      @IsClosed.{u_1} G inst_1
        (@SetLike.coe.{u_1, u_1} (@Subgroup.{u_1} G inst) G (@Subgroup.instSetLike.{u_1} G inst)
          (@MulAction.stabilizer.{u_1, u_2} G Ω inst inst_3 x)))
  (hcard : Not (@Dvd.dvd.{0} Nat Nat.instDvd p (Nat.card.{u_2} Ω))),
  @Exists.{u_2 + 1} Ω fun (x : Ω) =>
    ∀ (g : G),
      @Eq.{u_2 + 1} Ω
        (@HSMul.hSMul.{u_1, u_2, u_2} G Ω Ω
          (@instHSMul.{u_1, u_2} G Ω
            (@SemigroupAction.toSMul.{u_1, u_2} G Ω
              (@Monoid.toSemigroup.{u_1} G (@DivInvMonoid.toMonoid.{u_1} G (@Group.toDivInvMonoid.{u_1} G inst)))
              (@MulAction.toSemigroupAction.{u_1, u_2} G Ω
                (@DivInvMonoid.toMonoid.{u_1} G (@Group.toDivInvMonoid.{u_1} G inst)) inst_3)))
          g x)
        x :=
  @LocalConjugacy.Proof.LocalConjugacy.proP_fixed_point_preparedProof
