-- Prove2me | solution 1 for GlobalTheory.ThLoc.GoodTwo.IsogenyReduction.G_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:06:39.771881+00:00
-- url     : https://prove2.me/submissions/d90fe2b6-d69f-4d8c-a0d5-a267658de7c0

import Mathlib
import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_78.hex_7e.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_Deuring
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementH
import Definitions.hex_db.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPC
import Definitions.hex_0d.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ExistsNormEqTwoPow
import Definitions.hex_3e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodReductionAlgebraicWeierstrassModel
import Definitions.hex_dd.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUnitConjugateNormTwoPowerTwoAdic
import Theorems.hex_f2.hex_dd.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_algebraMap_mkO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.GoodTwo.AlgebraicValuationTrichotomy.algebraMap_mkO



set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Filter Topology
open GlobalTheory GlobalTheory.ThLoc GlobalTheory.ThLoc.GoodTwo
open PI.GoodTwo
open GlobalTheory.ThLoc.GoodTwo.IsogenyReduction
namespace GlobalTheory.ThLoc.GoodTwo.IsogenyReduction
theorem _root_.solution (L L' : PeriodPair) (t : ℂ) (h2t : 2 * t ∈ L.lattice)
    (hL' : ∀ z, z ∈ L'.lattice ↔ (z ∈ L.lattice ∨ z - t ∈ L.lattice)) (ht : t ∉ L.lattice)
    (k : ℕ) (hk : 2 < k) :
    L'.G k = L.G k + L.sumInvPow t k := by
  set f : ℂ → ℂ := fun z => (z ^ k)⁻¹ with hf
  set A : Set ℂ := (L.lattice : Set ℂ) with hA
  set B : Set ℂ := {z | z - t ∈ L.lattice} with hB
  have hAs : HasSum (f ∘ (Subtype.val : A → ℂ)) (L.G k) := by
    have := L.hasSum_sumInvPow 0 hk
    simp only [sub_zero, PeriodPair.sumInvPow_zero] at this
    exact this
  let e : L.lattice ≃ B :=
    { toFun := fun l => ⟨l.1 - t, by
        show l.1 - t - t ∈ L.lattice
        have := L.lattice.sub_mem l.2 h2t
        rwa [show l.1 - 2 * t = l.1 - t - t by ring] at this⟩
      invFun := fun z => ⟨z.1 + t, by
        have h1 : z.1 - t ∈ L.lattice := z.2
        have := L.lattice.add_mem h1 h2t
        rwa [show z.1 - t + 2 * t = z.1 + t by ring] at this⟩
      left_inv := fun l => by ext; simp
      right_inv := fun z => by ext; simp }
  have hBs : HasSum (f ∘ (Subtype.val : B → ℂ)) (L.sumInvPow t k) := by
    rw [← e.hasSum_iff]
    have := L.hasSum_sumInvPow t hk
    convert this using 1
    funext l; rfl
  have hdis : Disjoint A B := by
    rw [Set.disjoint_left]
    intro z hzA hzB
    apply ht
    have := L.lattice.sub_mem hzA hzB
    simpa using this
  have hU := hAs.add_disjoint hdis hBs
  have hset : (L'.lattice : Set ℂ) = A ∪ B := by
    ext z
    simp only [Set.mem_union, A, B, Set.mem_ofPred_eq, SetLike.mem_coe]
    exact hL' z
  rw [hasSum_subtype_iff_indicator, ← hset, ← hasSum_subtype_iff_indicator] at hU
  exact hU.tsum_eq
end GlobalTheory.ThLoc.GoodTwo.IsogenyReduction
