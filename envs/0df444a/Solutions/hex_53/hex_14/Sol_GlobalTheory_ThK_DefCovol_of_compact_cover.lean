-- Prove2me | solution 1 for GlobalTheory.ThK.DefCovol.of_compact_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:22:32.270564+00:00
-- url     : https://prove2.me/submissions/e3e2f7d6-e3b2-4fa4-88e6-5f0bcdd112c8

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_dc.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicDoubleCosetFinite
import Definitions.hex_9b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicFundamentalDomainHaarSecond
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_a0.hex_75.Thm_GlobalTheory_CuspDecay_measure_lt_top
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DefCovol
open scoped Pointwise
namespace GlobalTheory.ThK.DefCovol
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G] (Γ : Subgroup G) [Countable Γ] (C : Set G) (hC : IsCompact C)
    (hcov : ∀ h : G, ∃ γ ∈ Γ, ∃ s ∈ C, h = γ * s) (μ : Measure G) [μ.IsHaarMeasure] (𝓕 : Set G)
    (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) :
    μ 𝓕 < ⊤ ∧ ∀ φ : G → ℂ, Continuous φ → (∀ γ ∈ Γ, ∀ h, φ (γ * h) = φ h) → ∃ M : ℝ, ∀ h, ‖φ h‖ ≤ M := by
  refine ⟨?_, fun φ hφ hinv => ?_⟩
  · have hsub : 𝓕 ⊆ ⋃ γ : Γ, γ • C ∩ 𝓕 := by
      intro x hx
      obtain ⟨γ, hγ, s, hs, rfl⟩ := hcov x
      exact Set.mem_iUnion.2 ⟨⟨γ, hγ⟩, Set.mem_smul_set.2 ⟨s, hs, rfl⟩, hx⟩
    calc μ 𝓕 ≤ μ (⋃ γ : Γ, γ • C ∩ 𝓕) := measure_mono hsub
      _ ≤ ∑' γ : Γ, μ (γ • C ∩ 𝓕) := measure_iUnion_le _
      _ = μ C := (h𝓕.measure_eq_tsum C).symm
      _ < ⊤ := hC.measure_lt_top
  · obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hφ.continuousOn
    refine ⟨M, fun h => ?_⟩
    obtain ⟨γ, hγ, s, hs, rfl⟩ := hcov h
    rw [hinv γ hγ s]
    exact hM s hs
end GlobalTheory.ThK.DefCovol
