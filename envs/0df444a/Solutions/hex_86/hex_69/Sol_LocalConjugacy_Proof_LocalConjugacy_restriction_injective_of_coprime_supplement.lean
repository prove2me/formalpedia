-- Prove2me | solution 1 for LocalConjugacy.Proof.LocalConjugacy.restriction_injective_of_coprime_supplement
-- status  : ACCEPTED   (prove)
-- author  : @burkh4rt
-- created : 2026-09-30T16:51:15.089487+00:00
-- url     : https://prove2.me/submissions/8c7906cd-5155-4374-8c74-90ca80c91581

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
import Theorems.hex_87.hex_fd.Thm_LocalConjugacy_Proof_LocalConjugacy_card_intertwiners
import Theorems.hex_7e.hex_5c.Thm_LocalConjugacy_Proof_LocalConjugacy_proP_fixed_point

/-! Kernel-checked proof and its local helpers, retaining their original scopes. -/

section




namespace LocalConjugacy.Proof

namespace LocalConjugacy

variable {J N : Type*} [Group J] [Group N]
  [TopologicalSpace J] [TopologicalSpace N] [MulDistribMulAction J N]









/-- Restriction to a normal subgroup is injective on finite `p`-coefficient
cohomology when there is a pro-`q` supplement, with `q ≠ p`. -/
private theorem restriction_injective_of_coprime_supplement_preparedProof
    [Profinite J] [IsTopologicalGroup N] [DiscreteTopology N]
    [ContinuousSMul J N] [Finite N] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hne : q ≠ p) (hN : IsPGroup p N)
    (K Q : Subgroup J) [K.Normal] (hQ : IsProP q Q) (hs : Supplements K Q)
    (f g : Cocycle (N := N) (⊤ : Subgroup J))
    (hr : Cohomologous (restrictCocycle (show K ≤ ⊤ from le_top) f) (restrictCocycle le_top g)) :
    Cohomologous f g := by
  obtain ⟨n₀, hn₀⟩ := hr
  obtain ⟨k, hk⟩ := card_intertwiners hN K f g n₀ hn₀
  let a := MulDistribMulAction.toMulAut J N
  have hcont (n : N) : Continuous (fun x : Q =>
      f.toFun ⟨x, trivial⟩ * a x n * (g.toFun ⟨x, trivial⟩)⁻¹) :=
    ((f.continuous_toFun.comp (continuous_subtype_val.subtype_mk _)).mul
      (continuous_subtype_val.smul continuous_const)).mul
      (g.continuous_toFun.comp (continuous_subtype_val.subtype_mk _)).inv
  letI := intertwiningAction f g
  let T := MulAction.fixedPoints K N
  have hc (n : T) : IsClosed (MulAction.stabilizer Q n : Set Q) := by
    have he : (MulAction.stabilizer Q n : Set Q) =
        {x : Q | f.toFun ⟨x, trivial⟩ * a x n.val * (g.toFun ⟨x, trivial⟩)⁻¹ = n.val} := by
      ext x
      exact Subtype.ext_iff
    rw [he]
    exact isClosed_eq (hcont n.val) continuous_const
  have hcard : ¬ q ∣ Nat.card T := by
    rw [hk]
    exact fun h => hne ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime)
      (Fact.out : p.Prime)).mp ((Fact.out : q.Prime).dvd_of_dvd_pow h))
  obtain ⟨n, hn⟩ := proP_fixed_point hQ hc hcard
  have hglobal (j : J) : j • (n.val : N) = n.val := by
    obtain ⟨x, hx, y, hy, rfl⟩ := hs j
    rw [mul_smul]
    have hy' : y • (n.val : N) = n.val := congrArg Subtype.val (hn ⟨y, hy⟩)
    rw [hy']
    exact n.property ⟨x, hx⟩
  refine ⟨n.val, fun j => ?_⟩
  have he := hglobal j
  change f.toFun j * a j n.val * (g.toFun j)⁻¹ = n.val at he
  change g.toFun j = n.val⁻¹ * f.toFun j * a j n.val
  calc
    g.toFun j = n.val⁻¹ * (f.toFun j * a j n.val * (g.toFun j)⁻¹) * g.toFun j := by rw [he]; group
    _ = n.val⁻¹ * f.toFun j * a j n.val := by group

end LocalConjugacy

end LocalConjugacy.Proof

end

universe u_1 u_2

theorem solution :
∀ {J : Type u_1} {N : Type u_2} [inst : Group.{u_1} J] [inst_1 : Group.{u_2} N] [inst_2 : TopologicalSpace.{u_1} J]
  [inst_3 : TopologicalSpace.{u_2} N]
  [inst_4 :
    @MulDistribMulAction.{u_1, u_2} J N (@DivInvMonoid.toMonoid.{u_1} J (@Group.toDivInvMonoid.{u_1} J inst))
      (@DivInvMonoid.toMonoid.{u_2} N (@Group.toDivInvMonoid.{u_2} N inst_1))]
  [@LocalConjugacy.Proof.LocalConjugacy.Profinite.{u_1} J inst inst_2] [@IsTopologicalGroup.{u_2} N inst_3 inst_1]
  [@DiscreteTopology.{u_2} N inst_3]
  [@ContinuousSMul.{u_1, u_2} J N
      (@SemigroupAction.toSMul.{u_1, u_2} J N
        (@Monoid.toSemigroup.{u_1} J (@DivInvMonoid.toMonoid.{u_1} J (@Group.toDivInvMonoid.{u_1} J inst)))
        (@MulAction.toSemigroupAction.{u_1, u_2} J N
          (@DivInvMonoid.toMonoid.{u_1} J (@Group.toDivInvMonoid.{u_1} J inst))
          (@MulDistribMulAction.toMulAction.{u_1, u_2} J N
            (@DivInvMonoid.toMonoid.{u_1} J (@Group.toDivInvMonoid.{u_1} J inst))
            (@DivInvMonoid.toMonoid.{u_2} N (@Group.toDivInvMonoid.{u_2} N inst_1)) inst_4)))
      inst_2 inst_3]
  [Finite.{u_2 + 1} N] {p q : Nat} [Fact (Nat.Prime p)] [Fact (Nat.Prime q)] (hne : @Ne.{1} Nat q p)
  (hN : @IsPGroup.{u_2} p N inst_1) (K Q : @Subgroup.{u_1} J inst) [@Subgroup.Normal.{u_1} J inst K]
  (hQ :
    @LocalConjugacy.Proof.LocalConjugacy.IsProP.{u_1} q
      (@Subtype.{u_1 + 1} J fun (x : J) =>
        @Membership.mem.{u_1, u_1} J (@Subgroup.{u_1} J inst)
          (@SetLike.instMembership.{u_1, u_1} (@Subgroup.{u_1} J inst) J (@Subgroup.instSetLike.{u_1} J inst)) Q x)
      (@Subgroup.toGroup.{u_1} J inst Q)
      (@instTopologicalSpaceSubtype.{u_1} J
        (fun (x : J) =>
          @Membership.mem.{u_1, u_1} J (@Subgroup.{u_1} J inst)
            (@SetLike.instMembership.{u_1, u_1} (@Subgroup.{u_1} J inst) J (@Subgroup.instSetLike.{u_1} J inst)) Q x)
        inst_2))
  (hs : @LocalConjugacy.Proof.LocalConjugacy.Supplements.{u_1} J inst K Q)
  (f g :
    @LocalConjugacy.Proof.LocalConjugacy.Cocycle.{u_1, u_2} J N inst inst_1 inst_2 inst_3 inst_4
      (@Top.top.{u_1} (@Subgroup.{u_1} J inst) (@Subgroup.instTop.{u_1} J inst)))
  (hr :
    @LocalConjugacy.Proof.LocalConjugacy.Cohomologous.{u_1, u_2} J N inst inst_1 inst_2 inst_3 inst_4 K
      (@LocalConjugacy.Proof.LocalConjugacy.restrictCocycle.{u_1, u_2} J N inst inst_1 inst_2 inst_3 inst_4 K
        (@Top.top.{u_1} (@Subgroup.{u_1} J inst) (@Subgroup.instTop.{u_1} J inst))
        (have this :
          @LE.le.{u_1} (@Subgroup.{u_1} J inst)
            (@Preorder.toLE.{u_1} (@Subgroup.{u_1} J inst)
              (@PartialOrder.toPreorder.{u_1} (@Subgroup.{u_1} J inst) (@Subgroup.instPartialOrder.{u_1} J inst)))
            K (@Top.top.{u_1} (@Subgroup.{u_1} J inst) (@Subgroup.instTop.{u_1} J inst)) :=
          @le_top.{u_1} (@Subgroup.{u_1} J inst)
            (@Preorder.toLE.{u_1} (@Subgroup.{u_1} J inst)
              (@PartialOrder.toPreorder.{u_1} (@Subgroup.{u_1} J inst) (@Subgroup.instPartialOrder.{u_1} J inst)))
            (@BoundedOrder.toOrderTop.{u_1} (@Subgroup.{u_1} J inst)
              (@Preorder.toLE.{u_1} (@Subgroup.{u_1} J inst)
                (@PartialOrder.toPreorder.{u_1} (@Subgroup.{u_1} J inst) (@Subgroup.instPartialOrder.{u_1} J inst)))
              (@CompleteLattice.toBoundedOrder.{u_1} (@Subgroup.{u_1} J inst)
                (@Subgroup.instCompleteLattice.{u_1} J inst)))
            K;
        this)
        f)
      (@LocalConjugacy.Proof.LocalConjugacy.restrictCocycle.{u_1, u_2} J N inst inst_1 inst_2 inst_3 inst_4 K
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
          K)
        g)),
  @LocalConjugacy.Proof.LocalConjugacy.Cohomologous.{u_1, u_2} J N inst inst_1 inst_2 inst_3 inst_4
    (@Top.top.{u_1} (@Subgroup.{u_1} J inst) (@Subgroup.instTop.{u_1} J inst)) f g :=
  @LocalConjugacy.Proof.LocalConjugacy.restriction_injective_of_coprime_supplement_preparedProof
