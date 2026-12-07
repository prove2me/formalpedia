-- Prove2me | solution 1 for UpperTheory.Dv.LagrForm.integrable_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:15:59.852601+00:00
-- url     : https://prove2.me/submissions/52e84f19-8f66-46b5-aa0d-f4cf39a8b731

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_19.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerUnipotentRealisedOnAdelicSchwartz
import Definitions.hex_17.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealisedOnAdelicSchwartzWeylFourier
import Definitions.hex_5d.hex_9f.Def_Development_AutomorphicArithmetic_LocalEmbeddings_LagrForm
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_10.hex_eb.Thm_GroundTheory_Automorphic_GJMatrix_integrable_of_mem_schwartzBruhatPi
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open scoped Matrix Classical
namespace UpperTheory.Dv.LagrForm
variable {F : Type} [Field F] [NumberField F] {κ ι : Type} [Fintype κ] [Fintype ι]
private theorem haar_property_of_scalar_multiples (P : ∀ {m : MeasurableSpace (ι → AF F)}, @Measure (ι → AF F) m → Prop)
    (hP : ∀ c : NNReal, P (c • adeleMeasurePi F (ι := ι)))
    (μ : @Measure (ι → AF F) (borel _)) (hμ : @Measure.IsAddHaarMeasure _ _ _ (borel _) μ) : P μ := by
  let _ : MeasurableSpace (AdeleRing (𝓞 F) F) := measurableSpace_adeleRing F
  have : BorelSpace (AdeleRing (𝓞 F) F) := borelSpace_adeleRing F
  have hb : BorelSpace (ι → AdeleRing (𝓞 F) F) := Pi.borelSpace
  have key : ∀ (m : MeasurableSpace (ι → AF F)) (_ : m = MeasurableSpace.pi) (μ : @Measure (ι → AF F) m),
      @Measure.IsAddHaarMeasure _ _ _ m μ → P μ := by
    rintro m rfl μ hμ
    rw [Measure.isAddLeftInvariant_eq_smul μ (adeleMeasurePi F)]
    exact hP _
  exact key _ hb.measurable_eq.symm μ hμ
end UpperTheory.Dv.LagrForm
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open scoped Matrix Classical
open UpperTheory UpperTheory.Dv UpperTheory.Dv.LagrForm
variable {F : Type} [Field F] [NumberField F] {κ ι : Type} [Fintype κ] [Fintype ι]
namespace UpperTheory.Dv.LagrForm
theorem _root_.solution {φ : (ι → AF F) → ℂ} (hφ : φ ∈ schA F ι)
    (μ : @Measure (ι → AF F) (borel _)) (hμ : @Measure.IsAddHaarMeasure _ _ _ (borel _) μ) : Integrable φ μ := by
  refine haar_property_of_scalar_multiples (fun μ => Integrable φ μ) (fun c => ?_) μ hμ
  rw [GlobalTheory.AdelicSvN.Weyl.schA_eq] at hφ
  exact (integrable_of_mem_schwartzBruhatPi hφ).smul_measure_nnreal
end UpperTheory.Dv.LagrForm
