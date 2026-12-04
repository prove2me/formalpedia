-- Prove2me | solution 1 for GlobalTheory.SnMass.Inhab.exists_globData_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:49:25.719485+00:00
-- url     : https://prove2.me/submissions/fafd6465-d289-4f78-b394-c73085665be3

import Mathlib
import Definitions.hex_09.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MemConfTOfDetNeZero
import Definitions.hex_d6.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsUnitaryAdelicVolumeMeasure
import Definitions.hex_ac.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FundamentalDomainUnitaryAdelicExistsMeasureEq
import Definitions.hex_bc.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueIsStdChar
import Definitions.hex_00.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_OneAddZeta21PowSevenAddPowFourteenEqZero
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c0.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanEqTopOfSelfDual
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_77.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumPlacesEqTrace
import Theorems.hex_3b.hex_81.Thm_GlobalTheory_SnMass_Inhab_exists_isHaarOn
import Theorems.hex_63.hex_37.Thm_GlobalTheory_SnMass_Inhab_exists_globData
import Theorems.hex_e9.hex_52.Thm_GlobalTheory_SnMass_Inhab_selfDual_intLat
import Theorems.hex_6c.hex_d4.Thm_GlobalTheory_SnMass_Inhab_isModelAt_one
import Theorems.hex_89.hex_fe.Thm_GlobalTheory_SnMass_Inhab_isHermND_hStd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants GlobalTheory.SgAlg GlobalTheory.SgGlob
open Formalism.MainNotions.S (IsHaarOn)
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.Inhab
variable (E : Type) [Field E] [NumberField E]
namespace GlobalTheory.SnMass.Inhab
theorem _root_.solution {F : Type} [Field F] [NumberField F] [Algebra F E] (σ : E →ₐ[F] E)
    (hcm : IsCMExt F E σ) (hu : Algebra.FormallyUnramified (𝓞 F) (𝓞 E)) (k r : ℕ) :
    ∃ (μ : Measure (Mt k r)) (V₀ : ℝ≥0∞), V₀ ≠ 0 ∧ V₀ ≠ ⊤ ∧
      GlobData σ (hStd E k r) (intLat E _) (fun _ => 1) (fun _ => μ) V₀ := by
  obtain ⟨μ, hμ⟩ := exists_isHaarOn k r
  exact ⟨μ, exists_globData σ _ _ _ _ hcm hu (isHermND_hStd E σ k r) (selfDual_intLat E _ k r)
    (isModelAt_one E k r) fun _ => hμ⟩
end GlobalTheory.SnMass.Inhab
