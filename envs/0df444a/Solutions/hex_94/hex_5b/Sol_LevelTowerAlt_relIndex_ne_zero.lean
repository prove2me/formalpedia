-- Prove2me | solution 1 for LevelTowerAlt.relIndex_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:19:23.826371+00:00
-- url     : https://prove2.me/submissions/da6cabab-fa41-40a6-b6c2-25f95c8e2f61

import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_3b.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeDetIdeal
import Definitions.hex_a4.hex_49.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherFurther
import Definitions.hex_d2.hex_c5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemEig
import Theorems.hex_fe.hex_b2.Thm_LevelTowerAlt_relIndex_smul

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
variable {L V : Type} [Field L] [NumberField L] [AddCommGroup V] [Module L V] [Module (𝓞 L) V]
  [IsScalarTower (𝓞 L) L V]
namespace LevelTowerAlt
theorem _root_.solution {n : ℕ} {b : Fin n → V} (hb : LinearIndependent L b)
    {M X : Submodule (𝓞 L) V} (h1 : Sub M (Submodule.span (𝓞 L) (Set.range b)))
    (h2 : Sub (Submodule.span (𝓞 L) (Set.range b)) M) (h : Sub M X) :
    X.toAddSubgroup.relIndex M.toAddSubgroup ≠ 0 := by
  obtain ⟨c, hc, h⟩ := h
  have h3 := (relIndex_smul hb (Ideal.span {c}) (by rwa [Ne, Ideal.span_singleton_eq_bot]) h1 h2).1
  have hle : Ideal.span {c} • M ≤ X := by
    refine Submodule.smul_le.2 fun a ha x hx => ?_
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [mul_smul]
    exact X.smul_mem _ (h x hx)
  exact ne_zero_of_dvd_ne_zero h3 (AddSubgroup.relIndex_dvd_of_le_left _ fun x hx => hle hx)
end LevelTowerAlt
