-- Prove2me | solution 1 for GlobalTheory.TransDual.mem_localization_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:08:21.651206+00:00
-- url     : https://prove2.me/submissions/03de1fcf-919d-42a8-a0af-90a42f44c758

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
import Theorems.hex_8a.hex_84.Thm_GlobalTheory_TransDual_pair_smul_right
import Theorems.hex_b3.hex_9b.Thm_GlobalTheory_TransDual_pair_locP
import Theorems.hex_4c.hex_4e.Thm_GlobalTheory_TransDual_pair_denom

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
theorem _root_.solution (h : V →ₗ⋆[K] V →ₗ[K] K) (w : HeightOneSpectrum (𝓞 K)) (U : Submodule K V)
    (T D : Submodule (𝓞 K) V) (hT : T.FG)
    (hD : ∀ x ∈ U, x ∈ D ↔ ∀ y ∈ T, h y x ∈ (1 : Submodule (𝓞 K) K)) {x : V} (hx : x ∈ U) :
    x ∈ localization₂ w.asIdeal D ↔
      ∀ y ∈ localization₂ (conjPl w).asIdeal T, h y x ∈ localization₂ w.asIdeal (1 : Submodule (𝓞 K) K) := by
  rw [pair_locP]
  have hU : ∀ s : 𝓞 K, s • x ∈ U := fun s => by
    rw [← algebraMap_smul K s x]
    exact U.smul_mem _ hx
  constructor
  · rintro ⟨s, hs, hsx⟩ y hy
    refine ⟨s, hs, ?_⟩
    rw [← pair_smul_right]
    exact (hD _ (hU s)).1 hsx y hy
  · intro H
    obtain ⟨s, hs, hsy⟩ := pair_denom h w T hT x H
    exact ⟨s, hs, (hD _ (hU s)).2 hsy⟩
end GlobalTheory.TransDual
