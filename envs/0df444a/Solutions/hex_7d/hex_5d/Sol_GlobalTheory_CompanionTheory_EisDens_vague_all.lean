-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisDens.vague_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:04:40.731487+00:00
-- url     : https://prove2.me/submissions/ec9db549-16df-4e38-9a56-a4faf54385bb

import Mathlib
import Definitions.hex_99.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_EmDefs
import Definitions.hex_2a.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralLeOfMinor
import Theorems.hex_27.hex_8a.Thm_GlobalTheory_CompanionTheory_EisDens_sw_bump
import Theorems.hex_80.hex_02.Thm_GlobalTheory_CompanionTheory_EisDens_approx_tendsto
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisDens
variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
namespace GlobalTheory.CompanionTheory.EisDens
theorem _root_.solution (σ ν : Measure X) [IsFiniteMeasureOnCompacts σ] [IsFiniteMeasureOnCompacts ν]
    (m : ℕ → Measure X) (A : Submodule ℂ (X → ℂ)) (hA : PositivityTheory.Rg.Rsw.Em.Rich A)
    (hmi : ∀ j (f : X → ℂ), Integrable f σ → Integrable f (m j))
    (hνA : ∀ f ∈ A, Tendsto (fun j => ∫ z, f z ∂m j) atTop (𝓝 (∫ z, f z ∂ν)))
    (f : X → ℂ) (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun j => ∫ z, f z ∂m j) atTop (𝓝 (∫ z, f z ∂ν)) := by
  obtain ⟨b, hbA, hb0, hb⟩ := sw_bump A hA f hf hc
  have hbc := hA.cc b hbA
  have hbσ : Integrable b σ := hbc.1.integrable_of_hasCompactSupport hbc.2
  have hbm : ∀ j, Integrable (fun z => (b z).re) (m j) := fun j => (hmi j b hbσ).re
  have hbν : Integrable b ν := hbc.1.integrable_of_hasCompactSupport hbc.2
  refine approx_tendsto m ν f (fun z => (b z).re) (∫ z, b z ∂ν).re
    (fun j => hmi j f (hf.integrable_of_hasCompactSupport hc))
    hbm ?_ (hf.integrable_of_hasCompactSupport hc) hbν.re ?_
  · have := (Complex.continuous_re.tendsto _).comp (hνA b hbA)
    refine this.congr fun j => ?_
    exact (integral_re (hmi j b hbσ)).symm
  · intro ε hε
    obtain ⟨h, hhA, hh⟩ := hb ε hε
    have hhc := hA.cc h hhA
    exact ⟨h, fun j => hmi j h (hhc.1.integrable_of_hasCompactSupport hhc.2),
      hhc.1.integrable_of_hasCompactSupport hhc.2, hνA h hhA, hh⟩
end GlobalTheory.CompanionTheory.EisDens
