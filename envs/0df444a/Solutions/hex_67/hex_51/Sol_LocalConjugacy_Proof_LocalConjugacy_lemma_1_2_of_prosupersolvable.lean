-- Prove2me | solution 1 for LocalConjugacy.Proof.LocalConjugacy.lemma_1_2_of_prosupersolvable
-- status  : ACCEPTED   (prove)
-- author  : @burkh4rt
-- created : 2026-09-30T17:56:43.902875+00:00
-- url     : https://prove2.me/submissions/0337a8cb-9d67-4282-bc5e-71232613a8f3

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
import Theorems.hex_3d.hex_34.Thm_LocalConjugacy_Proof_LocalConjugacy_primaryDecomposition_of_equiv
import Theorems.hex_6c.hex_74.Thm_LocalConjugacy_Proof_LocalConjugacy_primaryDecomposition_pGroup_of_restriction
import Theorems.hex_06.hex_c0.Thm_LocalConjugacy_Proof_LocalConjugacy_primaryDecomposition_pi
import Theorems.hex_26.hex_6e.Thm_LocalConjugacy_Proof_LocalConjugacy_subgroup_quotient_factors
import Theorems.hex_52.hex_45.Thm_LocalConjugacy_Proof_LocalConjugacy_supersolvable_subgroup
import Theorems.hex_ac.hex_40.Thm_LocalConjugacy_Proof_LocalConjugacy_supersolvable_sylow_extension
import Theorems.hex_90.hex_44.Thm_LocalConjugacy_Proof_LocalConjugacy_supersolvable_sylow_restriction_injective

/-! Kernel-checked proof and its local helpers, retaining their original scopes. -/

section




namespace LocalConjugacy.Proof

namespace LocalConjugacy

section Algebra
variable {G F : Type*} [Group G] [Group F]





end Algebra

section Topology
variable {G F : Type*} [Group G] [Group F]
  [TopologicalSpace G] [TopologicalSpace F] [DiscreteTopology F]

/-- A continuous discrete quotient of a pronilpotent group is nilpotent. -/
private theorem nilpotent_of_pronilpotent_surjective (hG : Pronilpotent G)
    (f : G →* F) (hf : Continuous f) (hs : Function.Surjective f) : Group.IsNilpotent F := by
  let U : OpenNormalSubgroup G :=
    { toSubgroup := f.ker
      isOpen' := hf.isOpen_preimage _ (isOpen_discrete {1}) }
  letI := hG U
  exact Group.nilpotent_of_surjective (QuotientGroup.kerLift f)
    (QuotientGroup.lift_surjective_of_surjective _ f hs le_rfl)

/-- A continuous discrete quotient of a prosupersolvable group is
supersolvable, with the actual normal cyclic series transported. -/
private theorem supersolvable_of_prosupersolvable_surjective (hG : Prosupersolvable G)
    (f : G →* F) (hf : Continuous f) (hs : Function.Surjective f) : Supersolvable F := by
  let U : OpenNormalSubgroup G :=
    { toSubgroup := f.ker
      isOpen' := hf.isOpen_preimage _ (isOpen_discrete {1}) }
  exact supersolvable_of_surjective (hG U) (QuotientGroup.kerLift f)
    (QuotientGroup.lift_surjective_of_surjective _ f hs le_rfl)



end Topology

section Discrete
variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]

private theorem pronilpotent_iff_nilpotent : Pronilpotent G ↔ Group.IsNilpotent G := by
  constructor
  · intro h
    exact nilpotent_of_pronilpotent_surjective h (MonoidHom.id G) continuous_id Function.surjective_id
  · intro h
    letI := h
    intro U
    infer_instance



end Discrete
end LocalConjugacy

end LocalConjugacy.Proof

end

section




namespace LocalConjugacy.Proof

namespace LocalConjugacy





universe u





section Profinite
variable {G : Type*} [Group G] [TopologicalSpace G] [Profinite G]



/-- Closed subgroups of prosupersolvable groups are prosupersolvable.
The algebraic conclusion even holds for the induced topology on any subgroup. -/
private theorem prosupersolvable_subgroup (hG : Prosupersolvable G) (H : Subgroup G) :
    Prosupersolvable H := by
  intro V
  obtain ⟨U, f, hf⟩ := subgroup_quotient_factors H V
  exact supersolvable_of_surjective (supersolvable_subgroup (hG U) _) f hf





end Profinite
end LocalConjugacy

end LocalConjugacy.Proof

end

section




namespace LocalConjugacy.Proof

namespace LocalConjugacy

private theorem prosupersolvable_of_continuous_injective {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [Profinite G] [TopologicalSpace H] [Profinite H]
    (hG : Prosupersolvable G) (f : H →* G) (hf : Continuous f) (hi : Function.Injective f) :
    Prosupersolvable H := by
  let e : H ≃* f.range := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun x y he => hi (congrArg Subtype.val he), f.rangeRestrict_surjective⟩
  have he : Continuous e := hf.subtype_mk _
  have hei : Continuous e.symm := he.continuous_symm_of_equiv_compact_to_t2
  intro V
  exact supersolvable_of_prosupersolvable_surjective (prosupersolvable_subgroup hG f.range)
    ((QuotientGroup.mk' V.toSubgroup).comp e.symm.toMonoidHom)
    (continuous_quotient_mk'.comp hei)
    ((QuotientGroup.mk'_surjective V.toSubgroup).comp e.symm.surjective)

section Action
variable {J N : Type*} [Group J] [Group N]
  [TopologicalSpace J] [Profinite J] [TopologicalSpace N] [DiscreteTopology N] [Finite N]
  [MulDistribMulAction J N] [ContinuousSMul J N]



private theorem prosupersolvable_coefficient_embedding {A : Type*} [Group A]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [MulDistribMulAction J A] [ContinuousSMul J A]
    (hG : Prosupersolvable (ActionProduct J N)) (f : A →* N)
    (hi : Function.Injective f) (ha : ∀ (j : J) (a : A), f (j • a) = j • f a) :
    Prosupersolvable (ActionProduct J A) := by
  let φ : ActionProduct J A →* ActionProduct J N :=
    SemidirectProduct.map f (MonoidHom.id J) (fun j => MonoidHom.ext (ha j))
  apply prosupersolvable_of_continuous_injective hG φ
  · apply continuous_induced_rng.mpr
    exact (continuous_of_discreteTopology.comp actionProduct_continuous_left).prodMk
      actionProduct_continuous_right
  · intro x y he
    apply SemidirectProduct.ext
    · exact hi (congrArg (fun z : ActionProduct J N => z.left) he)
    · exact congrArg (fun z : ActionProduct J N => z.right) he

end Action
end LocalConjugacy

end LocalConjugacy.Proof

end

section




namespace LocalConjugacy.Proof

namespace LocalConjugacy

section Intermediate
variable {J : Type*} [Group J] [TopologicalSpace J] [Profinite J]





end Intermediate

section Rebase
variable {J N : Type*} [Group J] [Group N]
  [TopologicalSpace J] [TopologicalSpace N] [MulDistribMulAction J N]







end Rebase

section Restriction
variable {J N : Type*} [Group J] [Group N]
  [TopologicalSpace J] [Profinite J] [TopologicalSpace N] [DiscreteTopology N] [Finite N]
  [MulDistribMulAction J N] [ContinuousSMul J N]





/-- The primary restriction isomorphism for prosupersolvable semidirect
products, with a possibly infinite profinite acting group. -/
private theorem supersolvable_sylow_restriction
    (hG : Prosupersolvable (ActionProduct J N)) {p : ℕ} [Fact p.Prime]
    (hN : IsPGroup p N) (P : Subgroup J) (hP : IsSylowPro p ⊤ P) :
    RestrictionIsomorphism (N := N) ⊤ P le_top := by
  refine ⟨supersolvable_sylow_restriction_injective hG hN P hP, ?_⟩
  intro f hf
  obtain ⟨_, F, hF⟩ := supersolvable_sylow_extension hG hN P hP f hf
  exact ⟨F, hF⟩

end Restriction
end LocalConjugacy

end LocalConjugacy.Proof

end

section




namespace LocalConjugacy.Proof

namespace LocalConjugacy
namespace NilpotentCoefficients

variable {N : Type*} [Group N] [Finite N] [Group.IsNilpotent N]















variable {J : Type*} [Group J] [MulDistribMulAction J N]



attribute [local instance] factorAction

set_option backward.isDefEq.respectTransparency false in
private theorem productEquiv_smul (j : J) (x : ∀ p : PrimeIndex N, Factor N p) :
    productEquiv (j • x) = j • productEquiv x := by
  classical
  change Subgroup.noncommPiCoprod factors_commute (j • x) =
    (MulDistribMulAction.toMulAut J N j) (Subgroup.noncommPiCoprod factors_commute x)
  simp only [Subgroup.noncommPiCoprod_apply]
  exact (Finset.map_noncommProd Finset.univ (fun i : PrimeIndex N => (x i : N))
    (fun i _ k _ hik => factors_commute hik _ _ (x i).property (x k).property)
    (MulDistribMulAction.toMulAut J N j)).symm

variable [TopologicalSpace J] [TopologicalSpace N] [DiscreteTopology N] [ContinuousSMul J N]



end NilpotentCoefficients



end LocalConjugacy

end LocalConjugacy.Proof

end

section




namespace LocalConjugacy.Proof

namespace LocalConjugacy

/-- Lemma 1.2 in the prosupersolvable semidirect-product case. Each primary
coefficient subgroup inherits prosupersolvability by a continuous embedding. -/
private theorem lemma_1_2_of_prosupersolvable_preparedProof
    {J N : Type*} [Group J] [Group N] [TopologicalSpace J] [Profinite J]
    [TopologicalSpace N] [DiscreteTopology N] [Finite N]
    [MulDistribMulAction J N] [ContinuousSMul J N]
    (hN : Pronilpotent N) (hG : Prosupersolvable (ActionProduct J N))
    (P : PrimeDivisor J → Subgroup J) (hP : ∀ p, IsSylowPro p.val.val ⊤ (P p)) :
    PrimaryDecomposition (N := N) P := by
  letI := pronilpotent_iff_nilpotent.mp hN
  letI (p : NilpotentCoefficients.PrimeIndex N) :=
    NilpotentCoefficients.factorAction (J := J) p
  have h (p : NilpotentCoefficients.PrimeIndex N) :
      PrimaryDecomposition (N := NilpotentCoefficients.Factor N p) P := by
    have hGp : Prosupersolvable (ActionProduct J (NilpotentCoefficients.Factor N p)) :=
      prosupersolvable_coefficient_embedding hG (NilpotentCoefficients.Factor N p).subtype
        Subtype.val_injective (fun _ _ => rfl)
    exact primaryDecomposition_pGroup_of_restriction
      (NilpotentCoefficients.primarySylow p).isPGroup'
      (supersolvable_sylow_restriction hGp (NilpotentCoefficients.primarySylow p).isPGroup') P hP
  let e := (NilpotentCoefficients.productEquiv (N := N)).symm
  apply primaryDecomposition_of_equiv P e continuous_of_discreteTopology
    continuous_of_discreteTopology _ (primaryDecomposition_pi P h)
  intro j n
  apply e.symm.injective
  change NilpotentCoefficients.productEquiv (e (j • n)) =
    NilpotentCoefficients.productEquiv (j • e n)
  rw [NilpotentCoefficients.productEquiv_smul]
  exact (e.symm_apply_apply (j • n)).trans
    (congrArg (fun x => j • x) (e.symm_apply_apply n).symm)

variable {J N : Type*} [Group J] [Group N]
  [TopologicalSpace J] [TopologicalSpace N] [MulDistribMulAction J N]



end LocalConjugacy

end LocalConjugacy.Proof

end

universe u_1 u_2

theorem solution :
∀ {J : Type u_1} {N : Type u_2} [inst : Group.{u_1} J] [inst_1 : Group.{u_2} N] [inst_2 : TopologicalSpace.{u_1} J]
  [@LocalConjugacy.Proof.LocalConjugacy.Profinite.{u_1} J inst inst_2] [inst_4 : TopologicalSpace.{u_2} N]
  [@DiscreteTopology.{u_2} N inst_4] [Finite.{u_2 + 1} N]
  [inst_7 :
    @MulDistribMulAction.{u_1, u_2} J N (@DivInvMonoid.toMonoid.{u_1} J (@Group.toDivInvMonoid.{u_1} J inst))
      (@DivInvMonoid.toMonoid.{u_2} N (@Group.toDivInvMonoid.{u_2} N inst_1))]
  [@ContinuousSMul.{u_1, u_2} J N
      (@SemigroupAction.toSMul.{u_1, u_2} J N
        (@Monoid.toSemigroup.{u_1} J (@DivInvMonoid.toMonoid.{u_1} J (@Group.toDivInvMonoid.{u_1} J inst)))
        (@MulAction.toSemigroupAction.{u_1, u_2} J N
          (@DivInvMonoid.toMonoid.{u_1} J (@Group.toDivInvMonoid.{u_1} J inst))
          (@MulDistribMulAction.toMulAction.{u_1, u_2} J N
            (@DivInvMonoid.toMonoid.{u_1} J (@Group.toDivInvMonoid.{u_1} J inst))
            (@DivInvMonoid.toMonoid.{u_2} N (@Group.toDivInvMonoid.{u_2} N inst_1)) inst_7)))
      inst_2 inst_4]
  (hN : @LocalConjugacy.Proof.LocalConjugacy.Pronilpotent.{u_2} N inst_1 inst_4)
  (hG :
    @LocalConjugacy.Proof.LocalConjugacy.Prosupersolvable.{max u_2 u_1}
      (@LocalConjugacy.Proof.LocalConjugacy.ActionProduct.{u_1, u_2} J N inst inst_1 inst_7)
      (@SemidirectProduct.instGroup.{u_2, u_1} N J inst_1 inst
        (@MulDistribMulAction.toMulAut.{u_1, u_2} J N inst
          (@DivInvMonoid.toMonoid.{u_2} N (@Group.toDivInvMonoid.{u_2} N inst_1)) inst_7))
      (@LocalConjugacy.Proof.LocalConjugacy.semidirectTopology.{u_1, u_2} J N inst inst_1 inst_2 inst_4
        (@MulDistribMulAction.toMulAut.{u_1, u_2} J N inst
          (@DivInvMonoid.toMonoid.{u_2} N (@Group.toDivInvMonoid.{u_2} N inst_1)) inst_7)))
  (P : @LocalConjugacy.Proof.LocalConjugacy.PrimeDivisor.{u_1} J inst inst_2 → @Subgroup.{u_1} J inst)
  (hP :
    ∀ (p : @LocalConjugacy.Proof.LocalConjugacy.PrimeDivisor.{u_1} J inst inst_2),
      @LocalConjugacy.Proof.LocalConjugacy.IsSylowPro.{u_1}
        (@Subtype.val.{1} Nat (fun (p : Nat) => Nat.Prime p)
          (@Subtype.val.{1} Nat.Primes
            (fun (p : Nat.Primes) =>
              @Exists.{u_1 + 1} (@OpenNormalSubgroup.{u_1} J inst inst_2)
                fun (U : @OpenNormalSubgroup.{u_1} J inst inst_2) =>
                @Dvd.dvd.{0} Nat Nat.instDvd (@Subtype.val.{1} Nat (fun (p : Nat) => Nat.Prime p) p)
                  (Nat.card.{u_1}
                    (@HasQuotient.Quotient.{u_1, u_1} J (@Subgroup.{u_1} J inst)
                      (@QuotientGroup.instHasQuotientSubgroup.{u_1} J inst)
                      (@OpenSubgroup.toSubgroup.{u_1} J inst inst_2
                        (@OpenNormalSubgroup.toOpenSubgroup.{u_1} J inst inst_2 U)))))
            p))
        J inst inst_2 (@Top.top.{u_1} (@Subgroup.{u_1} J inst) (@Subgroup.instTop.{u_1} J inst)) (P p)),
  @LocalConjugacy.Proof.LocalConjugacy.PrimaryDecomposition.{u_1, u_2} J N inst inst_1 inst_2 inst_4 inst_7 P :=
  @LocalConjugacy.Proof.LocalConjugacy.lemma_1_2_of_prosupersolvable_preparedProof
