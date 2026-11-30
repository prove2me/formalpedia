-- Prove2me | solution 1 for LocalConjugacy.Proof.LocalConjugacy.conjugate_of_mutual_inclusions_finiteIndex
-- status  : ACCEPTED   (prove)
-- author  : @burkh4rt
-- created : 2026-09-30T16:45:54.453322+00:00
-- url     : https://prove2.me/submissions/fae1dafd-732f-425a-aa13-b2983c170edb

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

/-! The reductions needed to run Proposition 3.2's induction on `|N|`
while the ambient profinite group is allowed to be infinite. -/

namespace LocalConjugacy

section Algebra
variable {G : Type*} [Group G]







private theorem conjugate_of_mutual_inclusions_finiteIndex_preparedProof (H K : Subgroup G) [H.FiniteIndex]
    [K.FiniteIndex] (hHK : ∃ g : G, conjugate g H ≤ K)
    (hKH : ∃ g : G, conjugate g K ≤ H) : Conjugate H K := by
  obtain ⟨g, hg⟩ := hHK
  obtain ⟨k, hk⟩ := hKH
  have hgi : (conjugate g H).index = H.index := Subgroup.index_map_equiv H (MulAut.conj g)
  have hki : (conjugate k K).index = K.index := Subgroup.index_map_equiv K (MulAut.conj k)
  letI : (conjugate g H).FiniteIndex := ⟨hgi ▸ Subgroup.FiniteIndex.index_ne_zero⟩
  letI : (conjugate k K).FiniteIndex := ⟨hki ▸ Subgroup.FiniteIndex.index_ne_zero⟩
  refine ⟨g, eq_of_le_of_not_lt hg ?_⟩
  intro hlt
  have h₁ := Subgroup.index_strictAnti hlt
  have h₂ := Subgroup.index_antitone hk
  rw [hgi] at h₁
  rw [hki] at h₂
  omega

end Algebra

section Topology
variable {G F : Type*} [Group G] [Group F]
  [TopologicalSpace G] [Profinite G] [TopologicalSpace F] [Profinite F]







end Topology

section Profinite
variable {G : Type*} [Group G] [TopologicalSpace G] [Profinite G]









end Profinite
end LocalConjugacy

end LocalConjugacy.Proof

end

universe u_1

theorem solution :
∀ {G : Type u_1} [inst : Group.{u_1} G] (H K : @Subgroup.{u_1} G inst) [@Subgroup.FiniteIndex.{u_1} G inst H]
  [@Subgroup.FiniteIndex.{u_1} G inst K]
  (hHK :
    @Exists.{u_1 + 1} G fun (g : G) =>
      @LE.le.{u_1} (@Subgroup.{u_1} G inst)
        (@Preorder.toLE.{u_1} (@Subgroup.{u_1} G inst)
          (@PartialOrder.toPreorder.{u_1} (@Subgroup.{u_1} G inst) (@Subgroup.instPartialOrder.{u_1} G inst)))
        (@LocalConjugacy.Proof.LocalConjugacy.conjugate.{u_1} G inst g H) K)
  (hKH :
    @Exists.{u_1 + 1} G fun (g : G) =>
      @LE.le.{u_1} (@Subgroup.{u_1} G inst)
        (@Preorder.toLE.{u_1} (@Subgroup.{u_1} G inst)
          (@PartialOrder.toPreorder.{u_1} (@Subgroup.{u_1} G inst) (@Subgroup.instPartialOrder.{u_1} G inst)))
        (@LocalConjugacy.Proof.LocalConjugacy.conjugate.{u_1} G inst g K) H),
  @LocalConjugacy.Proof.LocalConjugacy.Conjugate.{u_1} G inst H K :=
  @LocalConjugacy.Proof.LocalConjugacy.conjugate_of_mutual_inclusions_finiteIndex_preparedProof
