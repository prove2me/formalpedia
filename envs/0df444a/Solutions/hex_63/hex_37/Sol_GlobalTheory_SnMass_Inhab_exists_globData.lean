-- Prove2me | solution 1 for GlobalTheory.SnMass.Inhab.exists_globData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:22:41.329481+00:00
-- url     : https://prove2.me/submissions/76d9f871-cd5e-4cdd-8f42-eb8dff3ff37b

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
import Theorems.hex_a5.hex_6a.Thm_GlobalTheory_SnMass_Inhab_exists_isVolM
import Theorems.hex_59.hex_07.Thm_GlobalTheory_Mem_VolFin_finVol
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_Mem_Vol_fundamentalDomain_adelicUnitary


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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.SnMass.Inhab
theorem _root_.solution (σ : E →ₐ[F] E) {k r : ℕ} (J : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) E)
    (Λ : Submodule (𝓞 E) (Fin (2 * r + k + 1) → E))
    (A : InfinitePlace E → Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)
    (μw : InfinitePlace E → Measure (Mt k r)) (hcm : IsCMExt F E σ)
    (hu : Algebra.FormallyUnramified (𝓞 F) (𝓞 E)) (hJ : IsHermND σ J)
    (hΛ : GlobalTheory.SgGlob.SelfDual (σ : E →+* E) J Λ) (hA : IsModelAt J A)
    (hμw : ∀ w, IsHaarOn (UH (Hpk k r)) (μw w)) : ∃ V₀, V₀ ≠ 0 ∧ V₀ ≠ ⊤ ∧ GlobData σ J Λ A μw V₀ := by
  obtain ⟨μ, hμ⟩ := exists_isVolM σ J Λ A μw hcm hJ hΛ hA hμw
  obtain ⟨⟨D, hD⟩, h⟩ := GlobalTheory.Mem.Vol.fundamentalDomain_adelicUnitary F E σ _ J μ hμ.1
  exact ⟨μ D, (h D D hD hD).2, (GlobalTheory.Mem.VolFin.finVol F E σ hcm _ J hJ μ hμ.1 D hD).ne,
    hcm, hu, hJ, hΛ, hA, hμw, μ, D, hμ, hD, rfl⟩
end GlobalTheory.SnMass.Inhab
