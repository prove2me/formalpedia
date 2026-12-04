-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhitFree.AvgInf.Lim.exists_cutoffs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:08:50.30948+00:00
-- url     : https://prove2.me/submissions/43f03390-93ef-448c-a249-03479830ae09

import Mathlib
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSplitK
import Definitions.hex_05.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DisintegrationAlongContinuousQuotientMap
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_70.hex_62.Thm_GlobalTheory_Mass_IsFinProj_continuous
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WhitFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WhitFree.AvgInf GlobalTheory.CompanionTheory.WhitFree.AvgInf.Lim
open Filter Topology
variable {V : Type} [TopologicalSpace V] [T2Space V] [LocallyCompactSpace V] [SecondCountableTopology V]
namespace GlobalTheory.CompanionTheory.WhitFree.AvgInf.Lim
theorem _root_.solution {U : Set V} (hU : IsOpen U) :
    ∃ χ : ℕ → V → ℝ, (∀ n, Continuous (χ n) ∧ HasCompactSupport (χ n) ∧ tsupport (χ n) ⊆ U ∧
      ∀ X, 0 ≤ χ n X ∧ χ n X ≤ 1) ∧ ∀ X ∈ U, ∀ᶠ n in atTop, χ n X = 1 := by
  haveI : LocallyCompactSpace U := hU.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have hK : ∀ n, IsCompact (Subtype.val '' compactCovering U n) := fun n =>
    (isCompact_compactCovering U n).image continuous_subtype_val
  have hKU : ∀ n, Subtype.val '' compactCovering U n ⊆ U := by
    rintro n _ ⟨x, -, rfl⟩
    exact x.2
  choose χ h1 h2 h3 h4 using fun n =>
    exists_continuousMap_one_of_isCompact_subset_isOpen (hK n) hU (hKU n)
  refine ⟨fun n => χ n, fun n => ⟨(χ n).continuous, h2 n, h3 n, fun X => h4 n X⟩, fun X hX => ?_⟩
  obtain ⟨n0, hn0⟩ := exists_mem_compactCovering (⟨X, hX⟩ : U)
  filter_upwards [eventually_ge_atTop n0] with n hn
  exact h1 n ⟨⟨X, hX⟩, compactCovering_subset U hn hn0, rfl⟩
end GlobalTheory.CompanionTheory.WhitFree.AvgInf.Lim
