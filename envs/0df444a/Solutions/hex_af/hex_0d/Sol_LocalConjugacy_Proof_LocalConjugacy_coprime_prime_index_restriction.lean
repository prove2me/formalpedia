-- Prove2me | solution 1 for LocalConjugacy.Proof.LocalConjugacy.coprime_prime_index_restriction
-- status  : ACCEPTED   (prove)
-- author  : @burkh4rt
-- created : 2026-09-30T17:05:50.282847+00:00
-- url     : https://prove2.me/submissions/8a7d5b20-96ad-4440-aedb-1a62d860fbd8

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
import Theorems.hex_bc.hex_20.Thm_LocalConjugacy_Proof_LocalConjugacy_classAction_closed_stabilizers
import Theorems.hex_8f.hex_1a.Thm_LocalConjugacy_Proof_LocalConjugacy_exists_procyclic_supplement
import Theorems.hex_9d.hex_44.Thm_LocalConjugacy_Proof_LocalConjugacy_extend_fixed_cocycle
import Theorems.hex_ec.hex_dc.Thm_LocalConjugacy_Proof_LocalConjugacy_fixed_cocycle_trivial_on_intersection
import Theorems.hex_7e.hex_5c.Thm_LocalConjugacy_Proof_LocalConjugacy_proP_fixed_point
import Theorems.hex_86.hex_69.Thm_LocalConjugacy_Proof_LocalConjugacy_restriction_injective_of_coprime_supplement

/-! Kernel-checked proof and its local helpers, retaining their original scopes. -/

section




namespace LocalConjugacy.Proof

namespace LocalConjugacy

variable {J N : Type*} [Group J] [Group N]
  [TopologicalSpace J] [IsTopologicalGroup J] [TopologicalSpace N] [IsTopologicalGroup N]
  [MulDistribMulAction J N] [ContinuousSMul J N]













private theorem card_cohomologyClass {p : ℕ} [Fact p.Prime] (hN : IsPGroup p N)
    {K : Subgroup J} (f : Cocycle (N := N) K) [Finite (CohomologyClass f)] :
    ∃ k : ℕ, Nat.card (CohomologyClass f) = p ^ k := by
  letI := coefficientAction (N := N) K
  have he := Equiv.setCongr (orbit_eq_cohomologyClass f)
  letI : Finite (MulAction.orbit N f) := Finite.of_equiv (CohomologyClass f) he.symm
  obtain ⟨k, hk⟩ := hN.card_orbit f
  exact ⟨k, (Nat.card_congr he).symm.trans hk⟩









/-- The finite-orbit part of Proposition 2.1. It permits infinite `N` when
the particular cohomology class has finitely many representatives. -/
private theorem fixed_cocycle_of_finite_class [T2Space N]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : q ≠ p) (hN : IsPGroup p N)
    {K : Subgroup J} [K.Normal] (Q : Subgroup J) (hQ : IsProP q Q)
    (f : Cocycle (N := N) K) (hinv : InvariantUnder Q K f)
    [Finite (CohomologyClass f)] :
    ∃ g : Cocycle (N := N) K, Cohomologous f g ∧
      ∀ x : Q, twistCocycle g x = g := by
  letI := classAction f Q hinv
  obtain ⟨k, hk⟩ := card_cohomologyClass hN f
  have hn : ¬ q ∣ Nat.card (CohomologyClass f) := by
    rw [hk]
    exact fun h => hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp
      ((Fact.out : q.Prime).dvd_of_dvd_pow h))
  obtain ⟨g, hg⟩ := proP_fixed_point hQ (classAction_closed_stabilizers f Q hinv) hn
  exact ⟨g.val, g.property, fun x => congrArg Subtype.val (hg x)⟩

end LocalConjugacy

end LocalConjugacy.Proof

end

section




namespace LocalConjugacy.Proof

namespace LocalConjugacy

section
variable {J N : Type*} [Group J] [Group N]
  [TopologicalSpace J] [Profinite J] [TopologicalSpace N] [IsTopologicalGroup N]
  [DiscreteTopology N] [Finite N] [MulDistribMulAction J N] [ContinuousSMul J N]

/-- The prime-index restriction theorem for finite coefficients. Solvability
of the ambient group is not needed for this step. -/
private theorem coprime_prime_index_restriction_preparedProof
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hne : q ≠ p) (hN : IsPGroup p N)
    (K : Subgroup J) [K.Normal] (hK : IsClosed (K : Set J)) (hi : K.index = q) :
    RestrictionIsomorphism (N := N) ⊤ K le_top := by
  obtain ⟨Q, hQ, hcyc, hpro, hs⟩ := exists_procyclic_supplement K hK hi
  constructor
  · intro f g hr
    exact restriction_injective_of_coprime_supplement hne hN K Q hpro hs f g hr
  · intro f hf
    have hfQ : InvariantUnder Q K f := fun j _ => hf j trivial
    obtain ⟨g, hfg, hfix⟩ := fixed_cocycle_of_finite_class hne hN Q hpro f hfQ
    have htriv := fixed_cocycle_trivial_on_intersection
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (fun h => hne
        ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : q.Prime)).mp h).symm))
      hN K Q hcyc hpro g hfix
    obtain ⟨F, hF⟩ := extend_fixed_cocycle K Q hK hQ hs g hfix htriv
    refine ⟨F, ?_⟩
    change Cohomologous (restrictCocycle le_top F) f
    rw [hF]
    exact cohomologous_symm hfg
end

section
variable {J N : Type*} [Group J] [Group N]
  [TopologicalSpace J] [TopologicalSpace N] [MulDistribMulAction J N]


end

end LocalConjugacy

end LocalConjugacy.Proof

end

universe u_1 u_2

theorem solution :
∀ {J : Type u_1} {N : Type u_2} [inst : Group.{u_1} J] [inst_1 : Group.{u_2} N] [inst_2 : TopologicalSpace.{u_1} J]
  [@LocalConjugacy.Proof.LocalConjugacy.Profinite.{u_1} J inst inst_2] [inst_4 : TopologicalSpace.{u_2} N]
  [@IsTopologicalGroup.{u_2} N inst_4 inst_1] [@DiscreteTopology.{u_2} N inst_4] [Finite.{u_2 + 1} N]
  [inst_8 :
    @MulDistribMulAction.{u_1, u_2} J N (@DivInvMonoid.toMonoid.{u_1} J (@Group.toDivInvMonoid.{u_1} J inst))
      (@DivInvMonoid.toMonoid.{u_2} N (@Group.toDivInvMonoid.{u_2} N inst_1))]
  [@ContinuousSMul.{u_1, u_2} J N
      (@SemigroupAction.toSMul.{u_1, u_2} J N
        (@Monoid.toSemigroup.{u_1} J (@DivInvMonoid.toMonoid.{u_1} J (@Group.toDivInvMonoid.{u_1} J inst)))
        (@MulAction.toSemigroupAction.{u_1, u_2} J N
          (@DivInvMonoid.toMonoid.{u_1} J (@Group.toDivInvMonoid.{u_1} J inst))
          (@MulDistribMulAction.toMulAction.{u_1, u_2} J N
            (@DivInvMonoid.toMonoid.{u_1} J (@Group.toDivInvMonoid.{u_1} J inst))
            (@DivInvMonoid.toMonoid.{u_2} N (@Group.toDivInvMonoid.{u_2} N inst_1)) inst_8)))
      inst_2 inst_4]
  {p q : Nat} [Fact (Nat.Prime p)] [Fact (Nat.Prime q)] (hne : @Ne.{1} Nat q p) (hN : @IsPGroup.{u_2} p N inst_1)
  (K : @Subgroup.{u_1} J inst) [@Subgroup.Normal.{u_1} J inst K]
  (hK :
    @IsClosed.{u_1} J inst_2
      (@SetLike.coe.{u_1, u_1} (@Subgroup.{u_1} J inst) J (@Subgroup.instSetLike.{u_1} J inst) K))
  (hi : @Eq.{1} Nat (@Subgroup.index.{u_1} J inst K) q),
  @LocalConjugacy.Proof.LocalConjugacy.RestrictionIsomorphism.{u_1, u_2} J N inst inst_1 inst_2 inst_4 inst_8
    (@Top.top.{u_1} (@Subgroup.{u_1} J inst) (@Subgroup.instTop.{u_1} J inst)) K
    (@le_top.{u_1} (@Subgroup.{u_1} J inst)
      (@Preorder.toLE.{u_1} (@Subgroup.{u_1} J inst)
        (@PartialOrder.toPreorder.{u_1} (@Subgroup.{u_1} J inst) (@Subgroup.instPartialOrder.{u_1} J inst)))
      (@BoundedOrder.toOrderTop.{u_1} (@Subgroup.{u_1} J inst)
        (@Preorder.toLE.{u_1} (@Subgroup.{u_1} J inst)
          (@PartialOrder.toPreorder.{u_1} (@Subgroup.{u_1} J inst) (@Subgroup.instPartialOrder.{u_1} J inst)))
        (@CompleteLattice.toBoundedOrder.{u_1} (@Subgroup.{u_1} J inst) (@Subgroup.instCompleteLattice.{u_1} J inst)))
      K) :=
  @LocalConjugacy.Proof.LocalConjugacy.coprime_prime_index_restriction_preparedProof
