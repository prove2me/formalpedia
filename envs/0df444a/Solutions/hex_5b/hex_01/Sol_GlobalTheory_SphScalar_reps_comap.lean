-- Prove2me | solution 1 for GlobalTheory.SphScalar.reps_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:51:24.264481+00:00
-- url     : https://prove2.me/submissions/bfd31322-fd22-4771-ad06-ff2efc5253d4

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_7f.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InstCMHostS
import Definitions.hex_5c.hex_27.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsRow
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_c5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalLabelOperatorsOnHyperspecialFixedVector
import Definitions.hex_39.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalHeckeCombinationsCommuteFixedVectorsStatement
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_98.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumTranslatesEqDoubleCosetAverageStatement
import Definitions.hex_a9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankLeAleph0SmoothIrreducibleUnitaryAdelicStatement
import Definitions.hex_d2.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeScalarOnSphericalVectors
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram SphOp hyp)
open GlobalTheory.StdFrame (StdPsi)
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostI
noncomputable section
open GlobalTheory GlobalTheory.SphScalar
open GlobalTheory.SphLabelOps
variable {D : D7} {V : HSp D} {n : ℕ}
namespace GlobalTheory.SphScalar
theorem _root_.solution {G H : Type} [Group G] [Group H] [DecidableEq G] (ψ : G →* H) (hinj : Function.Injective ψ)
    (K : Subgroup H) (hK : ∀ k ∈ K, ∃ g, ψ g = k) (pre : H → G) (hpre : ∀ g, pre (ψ g) = g) {a : G}
    {R : Finset H} (hR : ∀ γ ∈ R, ∃ g, ψ g = γ) (h : Reps K (ψ a) R) : Reps (K.comap ψ) a (R.image pre) := by
  refine ⟨fun γ' hγ' => ?_, fun x hx => ?_⟩
  · obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hγ'
    obtain ⟨g, rfl⟩ := hR γ hγ
    obtain ⟨k1, hk1, k2, hk2, e⟩ := h.1 _ hγ
    obtain ⟨g1, rfl⟩ := hK k1 hk1
    obtain ⟨g2, rfl⟩ := hK k2 hk2
    refine ⟨g1, hk1, g2, hk2, ?_⟩
    rw [hpre]
    apply hinj
    rw [e, map_mul, map_mul]
  · obtain ⟨k1, hk1, k2, hk2, rfl⟩ := hx
    obtain ⟨γ, ⟨hγ, hγK⟩, huniq⟩ := h.2 (ψ k1 * ψ a * ψ k2) ⟨_, hk1, _, hk2, rfl⟩
    obtain ⟨g, rfl⟩ := hR γ hγ
    refine ⟨g, ⟨Finset.mem_image.2 ⟨ψ g, hγ, hpre g⟩, ?_⟩, ?_⟩
    · rw [Subgroup.mem_comap, map_mul, map_inv, map_mul, map_mul]
      exact hγK
    · rintro g' ⟨hg', hg'K⟩
      obtain ⟨γ', hγ', rfl⟩ := Finset.mem_image.1 hg'
      obtain ⟨g'', rfl⟩ := hR γ' hγ'
      rw [hpre] at hg'K ⊢
      rw [Subgroup.mem_comap, map_mul, map_inv, map_mul, map_mul] at hg'K
      exact hinj (huniq (ψ g'') ⟨hγ', hg'K⟩)
end GlobalTheory.SphScalar
