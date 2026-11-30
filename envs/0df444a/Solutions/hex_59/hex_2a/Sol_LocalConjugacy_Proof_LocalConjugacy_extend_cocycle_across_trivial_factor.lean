-- Prove2me | solution 1 for LocalConjugacy.Proof.LocalConjugacy.extend_cocycle_across_trivial_factor
-- status  : ACCEPTED   (prove)
-- author  : @burkh4rt
-- created : 2026-09-30T16:57:48.619614+00:00
-- url     : https://prove2.me/submissions/f5268acc-2594-4c6c-8be4-9a9233627f33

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



















section Cocycles
variable {J N : Type*} [Group J] [Group N]
  [TopologicalSpace J] [Profinite J] [TopologicalSpace N] [IsTopologicalGroup N]
  [MulDistribMulAction J N] [ContinuousSMul J N]

/-- The explicit inflation `F(mq) = f(q)` used in the Hall branch. -/
private theorem extend_cocycle_across_trivial_factor_preparedProof (M Q : Subgroup J) [M.Normal]
    (hM : IsClosed (M : Set J)) (hQ : IsClosed (Q : Set J)) (hs : M.IsComplement' Q)
    (hact : ∀ (m : M) (n : N), (m : J) • n = n) (f : Cocycle (N := N) Q) :
    ∃ F : Cocycle (N := N) (⊤ : Subgroup J), restrictCocycle le_top F = f := by
  letI := profinite_closed_subgroup M hM
  letI := profinite_closed_subgroup Q hQ
  let e : J ⧸ M ≃* Q := hs.symm.QuotientMulEquiv
  let r : J →* Q := e.toMonoidHom.comp (QuotientGroup.mk' M)
  have hr (m : M) (q : Q) : r ((m : J) * q) = q := by
    have hm1 : QuotientGroup.mk' M (m : J) = 1 :=
      (QuotientGroup.eq_one_iff (N := M) (m : J)).mpr m.property
    change e (QuotientGroup.mk' M ((m : J) * q)) = q
    rw [map_mul, hm1, one_mul]
    exact e.apply_symm_apply q
  have hm : Continuous hs.equiv.symm :=
    (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  have he : Continuous hs.equiv := hm.continuous_symm_of_equiv_compact_to_t2
  have hre (x : J) : r x = (hs.equiv x).2 := by
    conv_lhs => rw [← hs.equiv_fst_mul_equiv_snd x]
    exact hr _ _
  have hc : Continuous r := (continuous_snd.comp he).congr (fun x => (hre x).symm)
  have haction (x : J) (n : N) : x • n = (r x : J) • n := by
    rw [hre]
    conv_lhs => rw [← hs.equiv_fst_mul_equiv_snd x]
    rw [mul_smul, hact]
  let F : Cocycle (N := N) (⊤ : Subgroup J) :=
    { toFun := fun x => f.toFun (r x)
      continuous_toFun := f.continuous_toFun.comp (hc.comp continuous_subtype_val)
      map_mul := fun x y => by
        change f.toFun (r ((x : J) * y)) = _
        rw [r.map_mul, f.map_mul, haction (x : J)] }
  refine ⟨F, Cocycle.ext (fun q => ?_)⟩
  change f.toFun (r q) = f.toFun q
  have hq := hr 1 q
  simpa only [Subgroup.coe_one, one_mul] using congrArg f.toFun hq



end Cocycles
end LocalConjugacy

end LocalConjugacy.Proof

end

universe u_1 u_2

theorem solution :
∀ {J : Type u_1} {N : Type u_2} [inst : Group.{u_1} J] [inst_1 : Group.{u_2} N] [inst_2 : TopologicalSpace.{u_1} J]
  [@LocalConjugacy.Proof.LocalConjugacy.Profinite.{u_1} J inst inst_2] [inst_4 : TopologicalSpace.{u_2} N]
  [@IsTopologicalGroup.{u_2} N inst_4 inst_1]
  [inst_6 :
    @MulDistribMulAction.{u_1, u_2} J N (@DivInvMonoid.toMonoid.{u_1} J (@Group.toDivInvMonoid.{u_1} J inst))
      (@DivInvMonoid.toMonoid.{u_2} N (@Group.toDivInvMonoid.{u_2} N inst_1))]
  [@ContinuousSMul.{u_1, u_2} J N
      (@SemigroupAction.toSMul.{u_1, u_2} J N
        (@Monoid.toSemigroup.{u_1} J (@DivInvMonoid.toMonoid.{u_1} J (@Group.toDivInvMonoid.{u_1} J inst)))
        (@MulAction.toSemigroupAction.{u_1, u_2} J N
          (@DivInvMonoid.toMonoid.{u_1} J (@Group.toDivInvMonoid.{u_1} J inst))
          (@MulDistribMulAction.toMulAction.{u_1, u_2} J N
            (@DivInvMonoid.toMonoid.{u_1} J (@Group.toDivInvMonoid.{u_1} J inst))
            (@DivInvMonoid.toMonoid.{u_2} N (@Group.toDivInvMonoid.{u_2} N inst_1)) inst_6)))
      inst_2 inst_4]
  (M Q : @Subgroup.{u_1} J inst) [@Subgroup.Normal.{u_1} J inst M]
  (hM :
    @IsClosed.{u_1} J inst_2
      (@SetLike.coe.{u_1, u_1} (@Subgroup.{u_1} J inst) J (@Subgroup.instSetLike.{u_1} J inst) M))
  (hQ :
    @IsClosed.{u_1} J inst_2
      (@SetLike.coe.{u_1, u_1} (@Subgroup.{u_1} J inst) J (@Subgroup.instSetLike.{u_1} J inst) Q))
  (hs : @Subgroup.IsComplement'.{u_1} J inst M Q)
  (hact :
    ∀
      (m :
        @Subtype.{u_1 + 1} J fun (x : J) =>
          @Membership.mem.{u_1, u_1} J (@Subgroup.{u_1} J inst)
            (@SetLike.instMembership.{u_1, u_1} (@Subgroup.{u_1} J inst) J (@Subgroup.instSetLike.{u_1} J inst)) M x)
      (n : N),
      @Eq.{u_2 + 1} N
        (@HSMul.hSMul.{u_1, u_2, u_2} J N N
          (@instHSMul.{u_1, u_2} J N
            (@SemigroupAction.toSMul.{u_1, u_2} J N
              (@Monoid.toSemigroup.{u_1} J (@DivInvMonoid.toMonoid.{u_1} J (@Group.toDivInvMonoid.{u_1} J inst)))
              (@MulAction.toSemigroupAction.{u_1, u_2} J N
                (@DivInvMonoid.toMonoid.{u_1} J (@Group.toDivInvMonoid.{u_1} J inst))
                (@MulDistribMulAction.toMulAction.{u_1, u_2} J N
                  (@DivInvMonoid.toMonoid.{u_1} J (@Group.toDivInvMonoid.{u_1} J inst))
                  (@DivInvMonoid.toMonoid.{u_2} N (@Group.toDivInvMonoid.{u_2} N inst_1)) inst_6))))
          (@Subtype.val.{u_1 + 1} J
            (fun (x : J) =>
              @Membership.mem.{u_1, u_1} J (@Subgroup.{u_1} J inst)
                (@SetLike.instMembership.{u_1, u_1} (@Subgroup.{u_1} J inst) J (@Subgroup.instSetLike.{u_1} J inst)) M
                x)
            m)
          n)
        n)
  (f : @LocalConjugacy.Proof.LocalConjugacy.Cocycle.{u_1, u_2} J N inst inst_1 inst_2 inst_4 inst_6 Q),
  @Exists.{max (u_1 + 1) (u_2 + 1)}
    (@LocalConjugacy.Proof.LocalConjugacy.Cocycle.{u_1, u_2} J N inst inst_1 inst_2 inst_4 inst_6
      (@Top.top.{u_1} (@Subgroup.{u_1} J inst) (@Subgroup.instTop.{u_1} J inst)))
    fun
      (F :
        @LocalConjugacy.Proof.LocalConjugacy.Cocycle.{u_1, u_2} J N inst inst_1 inst_2 inst_4 inst_6
          (@Top.top.{u_1} (@Subgroup.{u_1} J inst) (@Subgroup.instTop.{u_1} J inst))) =>
    @Eq.{max (u_1 + 1) (u_2 + 1)}
      (@LocalConjugacy.Proof.LocalConjugacy.Cocycle.{u_1, u_2} J N inst inst_1 inst_2 inst_4 inst_6 Q)
      (@LocalConjugacy.Proof.LocalConjugacy.restrictCocycle.{u_1, u_2} J N inst inst_1 inst_2 inst_4 inst_6 Q
        (@Top.top.{u_1} (@Subgroup.{u_1} J inst)
          (@OrderTop.toTop.{u_1} (@Subgroup.{u_1} J inst)
            (@Preorder.toLE.{u_1} (@Subgroup.{u_1} J inst)
              (@PartialOrder.toPreorder.{u_1} (@Subgroup.{u_1} J inst) (@Subgroup.instPartialOrder.{u_1} J inst)))
            (@BoundedOrder.toOrderTop.{u_1} (@Subgroup.{u_1} J inst)
              (@Preorder.toLE.{u_1} (@Subgroup.{u_1} J inst)
                (@PartialOrder.toPreorder.{u_1} (@Subgroup.{u_1} J inst) (@Subgroup.instPartialOrder.{u_1} J inst)))
              (@CompleteLattice.toBoundedOrder.{u_1} (@Subgroup.{u_1} J inst)
                (@Subgroup.instCompleteLattice.{u_1} J inst)))))
        (@le_top.{u_1} (@Subgroup.{u_1} J inst)
          (@Preorder.toLE.{u_1} (@Subgroup.{u_1} J inst)
            (@PartialOrder.toPreorder.{u_1} (@Subgroup.{u_1} J inst) (@Subgroup.instPartialOrder.{u_1} J inst)))
          (@BoundedOrder.toOrderTop.{u_1} (@Subgroup.{u_1} J inst)
            (@Preorder.toLE.{u_1} (@Subgroup.{u_1} J inst)
              (@PartialOrder.toPreorder.{u_1} (@Subgroup.{u_1} J inst) (@Subgroup.instPartialOrder.{u_1} J inst)))
            (@CompleteLattice.toBoundedOrder.{u_1} (@Subgroup.{u_1} J inst)
              (@Subgroup.instCompleteLattice.{u_1} J inst)))
          Q)
        F)
      f :=
  @LocalConjugacy.Proof.LocalConjugacy.extend_cocycle_across_trivial_factor_preparedProof
