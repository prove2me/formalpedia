-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MM.isPlaces_of_hasRealPar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T13:18:32.842829+00:00
-- url     : https://prove2.me/submissions/629fd70c-cf1e-4b59-aa34-4e85ea6ea2ef

import Mathlib
import Definitions.hex_54.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjOne
import Definitions.hex_dc.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemSchwartzAOfIsMonoFock
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtensionAdeleRealComponentsCmType
import Definitions.hex_24.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPlacesOfHasRealPar
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_27.hex_07.Thm_GlobalTheory_CompanionTheory_IfrAdd_realPar_ne_zero
import Theorems.hex_e4.hex_15.Thm_GlobalTheory_Mem_VolExists_infEmb_bijective
import Theorems.hex_64.hex_d8.Thm_GlobalTheory_Mem_VolExists_infEmb_continuous
import Theorems.hex_73.hex_71.Thm_GlobalTheory_Mem_VolExists_infEmb_sigR
import Theorems.hex_23.hex_33.Thm_GlobalTheory_Mem_VolInfIso_infEmb_sigR
import Theorems.hex_7b.hex_58.Thm_GlobalTheory_Mem_Vol_isCMFam_host
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.MM
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MM
namespace GlobalTheory.CompanionTheory.MM
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (l : D.what₂.Tau → ℝ), IsCharAF D.host.F ψ → IsInfFam θ → HasRealPar ψ θ l → PositivityTheory.SiegelWeilFormula.Gen.IsPlaces D.sp.cm.sig ψ θ l ∧ Nonempty D.what₂.Tau := by
  intro D ψ θ l hψ hθ hl
  refine ⟨⟨fun τ => GlobalTheory.Mem.VolExists.infEmb_continuous (hθ τ),
    GlobalTheory.Mem.VolExists.infEmb_bijective (isCMExt_host D) (GlobalTheory.Mem.Vol.isCMFam_host _ D.host _ D.eTau) hθ,
    fun τ z => GlobalTheory.Mem.VolExists.infEmb_sigR (isCMExt_host D) (hθ τ) z,
    fun τ => GlobalTheory.CompanionTheory.IfrAdd.realPar_ne_zero hψ hθ hl τ, hl⟩, ?_⟩
  exact D.eTau.nonempty_congr.2 inferInstance
end GlobalTheory.CompanionTheory.MM
