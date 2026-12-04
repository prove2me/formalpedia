-- Prove2me | solution 1 for GlobalTheory.Cusp.constTerm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:06:17.274133+00:00
-- url     : https://prove2.me/submissions/42500f10-0873-42cf-8bc4-a18595b6e71a

import Mathlib
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_d0.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsIwasawaOfIsCompact
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_9f.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsCuspFunOnePlane_54a59303c9798c82
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_b5.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothAutomorphicFormRightTranslateFiniteAdelic
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_fc.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankOrth
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_2a.hex_d0.Thm_GlobalTheory_AutFunCompare_repr_vecOf
import Theorems.hex_1f.hex_fb.Thm_GlobalTheory_Cusp_constTermOn_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Mem.Th GlobalTheory.Doubling GlobalTheory.OpTrace
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp IsIsotropic extSub coordR act unipRad parab)
open GlobalTheory.AutFunCompare (vecOf colSpan repr_vecOf)
open scoped TensorProduct ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.Cusp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
variable {𝔉 : IsoFlag V} {φ : GA D V → ℂ}
namespace GlobalTheory.Cusp
theorem _root_.solution {ν : Measure (NA 𝔉)} [ν.IsHaarMeasure] {𝓕 : Set (NA 𝔉)} (h : IsFundamentalDomain (NQ 𝔉) 𝓕 ν)
    (hφ : LeftInv (GQ V) φ) (x : GA D V) : constTerm 𝔉 φ x = (ν.real 𝓕)⁻¹ • ∫ n in 𝓕, φ (n * x) ∂ν :=
  constTermOn_eq h hφ x
end GlobalTheory.Cusp
