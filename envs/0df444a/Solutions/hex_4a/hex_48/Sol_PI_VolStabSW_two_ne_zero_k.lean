-- Prove2me | solution 1 for PI.VolStabSW.two_ne_zero_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:28:37.602264+00:00
-- url     : https://prove2.me/submissions/5176b105-6f79-43e5-a598-ce4b65e12191

import Mathlib
import Definitions.hex_bb.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensCntL
import Definitions.hex_bc.hex_0c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensCntD
import Definitions.hex_41.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensCntQ
import Definitions.hex_2b.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensHL
import Definitions.hex_74.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensCnt
import Theorems.hex_b1.hex_c0.Thm_PI_VolStabSW_v_iO_lt_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.VolFromSW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F)) {σ : E →ₐ[F] E} (A : AntiB F E σ)
namespace PI.VolStabSW
theorem _root_.solution (h2 : Valued.v (algebraMap F (Fv F v) 2) = 1) :
    (2 : 𝓞 F ⧸ v.asIdeal) ≠ 0 := by
  intro h
  have h' : Ideal.Quotient.mk v.asIdeal (2 : 𝓞 F) = 0 := by rw [map_ofNat]; exact h
  rw [Ideal.Quotient.eq_zero_iff_mem, ← v_iO_lt_iff] at h'
  simp only [iO, map_ofNat] at h' h2
  rw [h2] at h'
  exact lt_irrefl _ h'
end PI.VolStabSW
