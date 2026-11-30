-- Prove2me | solution 1 for LevelTowerAlt.pow_mul_detIdeal_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:46:55.441248+00:00
-- url     : https://prove2.me/submissions/312390d3-2f68-46c2-b0fe-baf22f79df20

import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_3b.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeDetIdeal
import Definitions.hex_a4.hex_49.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherFurther
import Definitions.hex_d2.hex_c5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemEig
import Theorems.hex_ec.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_det_mem_detIdeal_f7c7f520f21e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelTowerAlt
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights
open scoped Pointwise
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K]
omit [NumberField K]
namespace LevelTowerAlt
theorem _root_.solution {n : ℕ} (𝔞 : Ideal (𝓞 K)) (E : Submodule (𝓞 K) (Fin n → 𝓞 K)) :
    𝔞 ^ n * detIdeal E ≤ detIdeal (𝔞 • E) := by
  have h1 : 𝔞 ^ n = Ideal.span (∏ _i : Fin n, (𝔞 : Set (𝓞 K))) := by
    rw [← Ideal.prod_span]
    simp
  rw [h1, detIdeal, Ideal.span_mul_span', Ideal.span_le]
  rintro _ ⟨a, ha, d, ⟨v, hv, rfl⟩, rfl⟩
  obtain ⟨g, hg, rfl⟩ := (Set.mem_fintype_prod _ _).1 ha
  have h := det_mem_detIdeal (𝔞 • E) (fun i => g i • v i) fun i => Submodule.smul_mem_smul (hg i) (hv i)
  have e : (Matrix.of fun i => g i • v i).det = (∏ i, g i) * (Matrix.of v).det :=
    Matrix.det_mul_column g (Matrix.of v)
  rw [e] at h
  exact h
end LevelTowerAlt
