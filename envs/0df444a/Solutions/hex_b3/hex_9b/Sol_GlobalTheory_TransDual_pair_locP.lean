-- Prove2me | solution 1 for GlobalTheory.TransDual.pair_locP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:56:00.067621+00:00
-- url     : https://prove2.me/submissions/673183ce-34b8-411b-be29-d36a09b7ee88

import Mathlib
import Definitions.hex_63.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSelfDualE
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_89.hex_c1.Def_Formalism_QuotientMetricDivisors_ProdFormula
import Definitions.hex_d4.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_MeanMaxLeaf_LeafMMFree
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeHasBasisAtEveryFinitePlace
import Definitions.hex_4a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualLatticeIsLatticeAndHermitianDual
import Definitions.hex_dc.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TransportedLatticeLocalizationFreeLeCoefficientSStatement
import Definitions.hex_f2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StdWeylLatticesFgAndSpanCoeffSpace
import Definitions.hex_17.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDualStatement
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TransportedWeylLatticeHermitianDuality
import Theorems.hex_fd.hex_63.Thm_GlobalTheory_TransDual_mem_localization_of_mem
import Theorems.hex_ac.hex_a7.Thm_GlobalTheory_TransDual_conj_not_mem
import Theorems.hex_e7.hex_5f.Thm_GlobalTheory_TransDual_pair_smul_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.DivisionValues GlobalTheory.TestLat Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open scoped Matrix ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.TransDual
open Formalism.HermitianLatticesTheory (localization₂)
variable {K : Type} [Field K] [NumberField K]
variable [StarRing K]
variable {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.TransDual
theorem _root_.solution (h : V →ₗ⋆[K] V →ₗ[K] K) (w : HeightOneSpectrum (𝓞 K)) (T : Submodule (𝓞 K) V) (x : V) :
    (∀ y ∈ localization₂ (conjPl w).asIdeal T, h y x ∈ localization₂ w.asIdeal (1 : Submodule (𝓞 K) K)) ↔
      ∀ y ∈ T, h y x ∈ localization₂ w.asIdeal (1 : Submodule (𝓞 K) K) := by
  refine ⟨fun H y hy => H y (mem_localization_of_mem _ hy), ?_⟩
  rintro H y ⟨t, ht, hy⟩
  obtain ⟨s, hs, hsy⟩ := H _ hy
  refine ⟨s * cO K t, Submonoid.mul_mem _ hs (conj_not_mem w ht), ?_⟩
  rwa [pair_smul_left, smul_smul] at hsy
end GlobalTheory.TransDual
