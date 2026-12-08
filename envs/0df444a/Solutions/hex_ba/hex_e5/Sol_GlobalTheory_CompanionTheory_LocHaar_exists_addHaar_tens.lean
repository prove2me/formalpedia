-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocHaar.exists_addHaar_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T17:07:28.768005+00:00
-- url     : https://prove2.me/submissions/de53d6f3-78d3-4f77-a9b9-38a43935aa75

import Mathlib
import Definitions.hex_54.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjOne
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_5e.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAddHaarTens
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_89.hex_cf.Thm_Formalism_IndefR_Eqv_G5_tens_facts
import Theorems.hex_f6.hex_3a.Thm_GlobalTheory_CompanionTheory_SW_LocFv_isLocR_Fv
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocHaar
namespace GlobalTheory.CompanionTheory.LocHaar
theorem _root_.solution (D : D7) (n : ℕ) :
    ∃ lamG : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers D.host.F),
      Measure (Fin n → HeckeCharacterZeroLocus.SiegelWeilU.Fv D.host.F v ⊗[D.host.F] D.host.E),
      ∀ v, (lamG v).IsAddHaarMeasure := by
  have key : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers D.host.F),
      ∃ μ : Measure (Fin n → HeckeCharacterZeroLocus.SiegelWeilU.Fv D.host.F v ⊗[D.host.F] D.host.E),
        μ.IsAddHaarMeasure := by
    intro v
    obtain ⟨tr, lc, sc, t2, -⟩ := GlobalTheory.CompanionTheory.SW.LocFv.isLocR_Fv D.host.F v
    obtain ⟨h1, h2, h3, h4, h5⟩ := Formalism.IndefR.Eqv.G5.tens_facts (F := D.host.F) (E := D.host.E)
      (HeckeCharacterZeroLocus.SiegelWeilU.Fv D.host.F v) D.sp.cm.deg2
    exact ⟨Measure.addHaar, inferInstance⟩
  choose lamG h using key
  exact ⟨lamG, h⟩
end GlobalTheory.CompanionTheory.LocHaar
