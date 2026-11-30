-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.pf_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:50:34.478036+00:00
-- url     : https://prove2.me/submissions/8a066cc2-d8c2-4626-9406-c76bac16df09

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_df.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LinearChangeEulerProductStatement
import Definitions.hex_e1.hex_c0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianMatrixEulerProduct
import Theorems.hex_28.hex_28.Thm_GlobalTheory_CompanionTheory_SW_PfHerm_Amat_det
import Theorems.hex_8c.hex_bf.Thm_GlobalTheory_CompanionTheory_SW_PfHerm_map_eq_of_coord
import Theorems.hex_de.hex_7f.Thm_GlobalTheory_CompanionTheory_SW_HaarCoord_conj_facts
import Theorems.hex_f6.hex_3a.Thm_GlobalTheory_CompanionTheory_SW_LocFv_isLocR_Fv
import Theorems.hex_46.hex_81.Thm_GlobalTheory_CompanionTheory_SW_isLocR_Ainf
import Theorems.hex_25.hex_49.Thm_GlobalTheory_T_addHaar_map_mulVec_eq_smul_at_all_places


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW
open PfHerm
namespace GlobalTheory.CompanionTheory.SW
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (g : Matrix (Fin n) (Fin n) E), g.det ≠ 0 → ∃ (cinf : ℝ≥0) (c : HeightOneSpectrum (𝓞 F) → ℝ≥0), IsUnitProd cinf c ∧ (∀ ν : Measure (HermR (Ainf F) σ n), ν.IsAddHaarMeasure → ∀ τ : HermR (Ainf F) σ n → HermR (Ainf F) σ n, (∀ S, (τ S : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)) = cT (sigR (Ainf F) σ) (g.map (inclR (Ainf F))) * (S : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)) * g.map (inclR (Ainf F))) → ν.map τ = cinf • ν) ∧ ∀ v : HeightOneSpectrum (𝓞 F), (∀ ν : Measure (HermR (Fv F v) σ n), ν.IsAddHaarMeasure → ∀ τ : HermR (Fv F v) σ n → HermR (Fv F v) σ n, (∀ S, (τ S : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) = cT (sigR (Fv F v) σ) (g.map (inclR (Fv F v))) * (S : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) * g.map (inclR (Fv F v))) → ν.map τ = c v • ν) := by
  intro F E _ _ _ _ _ σ hcm n g hg
  have h2 : Module.finrank F E = 2 := hcm.2.2.1
  haveI : Module.Finite F E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨hinv, δ, hδ, hσδ⟩ := HaarCoord.conj_facts hcm
  let b : Module.Basis (Fin 2) F E := Module.finBasisOfFinrankEq F E h2
  obtain ⟨cinf, c, hU, hI, hF⟩ := GlobalTheory.T.addHaar_map_mulVec_eq_smul_at_all_places F (Idx n 2) (Amat σ b g)
    (Amat_det hinv h2 hδ hσδ b hg)
  refine ⟨cinf, c, hU, ?_, fun v => ?_⟩
  · obtain ⟨l1, l2, l3, l4, -⟩ := isLocR_Ainf F hcm.1
    haveI : BorelSpace (Ainf F) := ⟨rfl⟩
    exact fun ν hν τ hτ => map_eq_of_coord hcm (Ainf F) b g cinf hI ν hν τ hτ
  · obtain ⟨l1, l2, l3, l4, -⟩ := LocFv.isLocR_Fv F v
    haveI : BorelSpace (Fv F v) := ⟨rfl⟩
    exact fun ν hν τ hτ => map_eq_of_coord hcm (Fv F v) b g (c v) (hF v) ν hν τ hτ
end GlobalTheory.CompanionTheory.SW
