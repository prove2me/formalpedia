-- Prove2me | solution 1 for LocMassOrdSC.measConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:00:09.22743+00:00
-- url     : https://prove2.me/submissions/a6382380-e841-48d4-8b1c-bb8f91eec8f1

import Definitions.hex_3f.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_ContinuousHRRight
import Definitions.hex_f6.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_MeasurableConjugateCompact
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_13.hex_71.Thm_LocMassOrdKv_kv_measurableSet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LocMassOrdSC
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory
  NumberField IsDedekindDomain LocMassOrdW
open scoped TensorProduct Classical
namespace LocMassOrdSC
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
    (Λ : Set (Fin n → E)) (hSD : IsSDLoc σ J v Λ) (y : HA (Fv F v) σ J) :
    MeasurableSet {g : HA (Fv F v) σ J | y * g * y⁻¹ ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v} := by
  have hc : Continuous fun g : HA (Fv F v) σ J => y * g * y⁻¹ :=
    (continuous_const.mul continuous_id).mul continuous_const
  exact hc.measurable (LocMassOrdKv.kv_measurableSet σ J v Λ hSD)
end LocMassOrdSC
