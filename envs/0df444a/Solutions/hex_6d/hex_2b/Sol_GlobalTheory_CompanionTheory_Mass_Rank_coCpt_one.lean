-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Mass.Rank.coCpt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:55:44.247209+00:00
-- url     : https://prove2.me/submissions/d2abfc7b-9849-4260-a179-3124ee86116b

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_c3.hex_4d.Def_Development_WeilBound_CoreStatements_ThetaDilations_ThetaLint
import Definitions.hex_3b.hex_ed.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilFormulaRange
import Definitions.hex_9c.hex_f2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SummableOneDivAbsNormSq
import Definitions.hex_32.hex_83.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_IntegralAlmostAllPlacesStatement
import Definitions.hex_78.hex_76.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianOneByOneIsScalarStatement
import Definitions.hex_3e.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VectorLengthFormulaOfParts
import Definitions.hex_2b.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cocompactness
import Definitions.hex_93.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFormulaOfTotalMassOne
import Theorems.hex_67.hex_51.Thm_GlobalTheory_CompanionTheory_Mass_Rank_aniso_one
import Theorems.hex_d8.hex_0e.Thm_GlobalTheory_CompanionTheory_SW_finVol_unitaryGroup
import Theorems.hex_84.hex_c6.Thm_GlobalTheory_CompanionTheory_SiegelRed_siegelSetUnitary
import Theorems.hex_aa.hex_d4.Thm_GlobalTheory_SiegelSet_Model_aniso_one
import Theorems.hex_4f.hex_dd.Thm_GlobalTheory_SiegelSet_Model_compact_quotient
import Theorems.hex_e6.hex_b7.Thm_GlobalTheory_SiegelWeilConvCompare_measure_fundamentalDomain_pos
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Mass GlobalTheory.CompanionTheory.Mass.Rank
open PositivityTheory.Rg.Base1 PositivityTheory.SiegelWeilFormula.Densx
namespace GlobalTheory.CompanionTheory.Mass.Rank
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) (J : Matrix (Fin 1) (Fin 1) E) (hJ : IsHermND σ J)
    (μ : Measure (HA (AF F) σ J)) (𝓕 : Set (HA (AF F) σ J)) (hμ : IsHaarH F E σ 1 J μ) (h𝓕 : IsFDH F E σ 1 J μ 𝓕) :
    (∃ C : Set (HA (AF F) σ J), IsCompact C ∧ ∀ h, ∃ γ : HFinIn (AF F) σ J, ∃ c ∈ C, h = γ • c) ∧ μ 𝓕 ≠ 0 ∧ μ 𝓕 ≠ ⊤ := by
  have hA := aniso_one σ J hJ
  have hW : GlobalTheory.SiegelSet.IsWittFrame σ J (0 : Matrix (Fin 1) (Fin 0) E) 0 :=
    ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _, fun z _ _ hz => hA z hz⟩
  obtain ⟨C, hC, hcov⟩ := GlobalTheory.SiegelSet.Model.compact_quotient GlobalTheory.CompanionTheory.SiegelRed.siegelSetUnitary hCM hJ hW
  refine ⟨⟨C, hC, fun h => ?_⟩, ?_, ?_⟩
  · obtain ⟨γ, hγ, c, hc, e⟩ := hcov h
    exact ⟨⟨γ, hγ⟩, c, hc, e⟩
  · exact (GlobalTheory.SiegelWeilConvCompare.measure_fundamentalDomain_pos F E σ 1 J μ hμ 𝓕 h𝓕).ne'
  · exact (((GlobalTheory.CompanionTheory.SW.finVol_unitaryGroup F E σ hCM 1 J hJ).2 μ hμ).2 𝓕 h𝓕).ne
end GlobalTheory.CompanionTheory.Mass.Rank
