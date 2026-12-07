-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Rodier.radical_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:06:22.634703+00:00
-- url     : https://prove2.me/submissions/41aed419-6827-463b-a337-e401f7f60be1

import Mathlib
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_65.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenFns
import Definitions.hex_1b.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentRadicalDecompositionNormal
import Definitions.hex_17.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellUnipotentUniquenessClosed
import Definitions.hex_6f.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothIntegralLinear
import Definitions.hex_c2.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentConjugationMeasureInvariant
import Definitions.hex_03.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellFunctionCompactSupportUnipotentStatement
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_79.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactSubgroupOfFinset
import Definitions.hex_53.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellJacquetIntegralVolume
import Theorems.hex_c1.hex_62.Thm_GlobalTheory_CompanionTheory_Rodier_RadInt_radInt_right
import Theorems.hex_d9.hex_d1.Thm_GlobalTheory_CompanionTheory_Rodier_RadInt_radInt_levi
import Theorems.hex_ad.hex_5f.Thm_GlobalTheory_CompanionTheory_Rodier_RadInt_radInt_indicator
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_4f.hex_3c.Thm_GlobalTheory_CompanionTheory_Rodier_LowerOpen_isClosed_unipU
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Leib GlobalTheory.CompanionTheory.Rodier
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.CompanionTheory.Rodier
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle), Continuous ψ → ∀ (h N : ℕ) (d : Fin h → ℕ) (hd : ∑ a, d a = N) {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (Levi k fun a => Fin (d a)) W), IsSmooth ρ → ∃ (J : openFns d hd ρ →ₗ[ℂ] W) (vol : Subgroup (GL (Fin N) k) → ℝ), (∀ (u : GL (Fin N) k) (hu : u ∈ unipU k d hd) (hb : u ∈ unipB k (Fin N)) (f f' : openFns d hd ρ), (f' : IndSp (stdBlocks d hd) ρ) = parInd (stdBlocks d hd) ρ u f → J f' = (whitChar ψ N ⟨u, hb⟩ : ℂ) • J f) ∧ (∀ (a : GL (Fin N) k) (ha : a ∈ unipL k d hd) (m : unipM k d), pm k (wOpen d hd) * a * (pm k (wOpen d hd))⁻¹ = leviEmb k (stdBlocks d hd) m.1 → ∀ f f' : openFns d hd ρ, (f' : IndSp (stdBlocks d hd) ρ) = parInd (stdBlocks d hd) ρ a f → J f' = ρ m.1 (J f)) ∧ ∀ L₀ : Subgroup (GL (Fin N) k), L₀ ≤ unipU k d hd → IsCompact (L₀ : Set (GL (Fin N) k)) → (∃ O : Set (GL (Fin N) k), IsOpen O ∧ O ∩ (unipU k d hd : Set (GL (Fin N) k)) = L₀) → 0 < vol L₀ ∧ ∀ (f : openFns d hd ρ) (v : W), (∀ (u : GL (Fin N) k) (hb : u ∈ unipB k (Fin N)), u ∈ L₀ → f.1.1.1 (pm k (wOpen d hd) * u) = (whitChar ψ N ⟨u, hb⟩ : ℂ) • v) → (∀ u ∈ unipU k d hd, u ∉ L₀ → f.1.1.1 (pm k (wOpen d hd) * u) = 0) → J f = (vol L₀ : ℂ) • v := by
  intro k _ _ _ _ ψ hψ h N d hd W _ _ ρ hρ
  letI : MeasurableSpace (unipU k d hd) := borel _
  haveI : BorelSpace (unipU k d hd) := ⟨rfl⟩
  haveI : LocallyCompactSpace (unipU k d hd) :=
    (RadInt.isClosed_unipU (k := k) (d := d) (hd := hd)).isClosedEmbedding_subtypeVal.locallyCompactSpace
  let μ : MeasureTheory.Measure (unipU k d hd) := MeasureTheory.Measure.haar
  exact ⟨RadInt.radInt hψ hρ μ, RadInt.volU μ,
    fun u hu hb f f' hf => RadInt.radInt_right hψ hρ μ u hu hb f f' hf,
    fun a ha m hm f f' hf => RadInt.radInt_levi hψ hρ μ a ha m hm f f' hf,
    fun L₀ h1 h2 h3 => RadInt.radInt_indicator hψ hρ μ L₀ h1 h2 h3⟩
end GlobalTheory.CompanionTheory.Rodier
