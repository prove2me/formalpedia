-- Prove2me | solution 1 for PI.LocMassTypM.eventually_pow_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:19:15.858602+00:00
-- url     : https://prove2.me/submissions/67cb0589-6049-45bd-9c59-d3d17910dbd8

import Definitions.hex_34.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_UnitaryLocalMassIdentity
import Definitions.hex_3f.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_ContinuousHRRight
import Definitions.hex_2a.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IsClosedCongruenceSubgroup
import Theorems.hex_d7.hex_70.Thm_PI_LocMassTypM_v_natCast_lt_one
import Theorems.hex_d7.hex_0e.Thm_PI_LocMassTypU_isOpen_oev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypM
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol MeasureTheory NumberField IsDedekindDomain
  Topology Filter
open scoped TensorProduct
open PI.LocMassTypW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] t2Space_fv_tensorProduct sc_tensV lc_tensV borel_tensV
variable {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
namespace PI.LocMassTypM
theorem _root_.solution {g : ℕ} (hgv : (g : 𝓞 F) ∈ v.asIdeal) {a : ℕ}
    (c : Fin a → Fv F v ⊗[F] E) : ∃ N : ℕ, ∀ i, (g : Fv F v) ^ N • c i ∈ OEv (E := E) v := by
  haveI : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  haveI := LocMassOrdSF.isModTop_tens (F := F) (E := E) (R := Fv F v)
  have ht := Valued.tendsto_zero_pow_of_v_lt_one (v_natCast_lt_one v hgv)
  have hev : ∀ i, ∀ᶠ N in atTop, (g : Fv F v) ^ N • c i ∈ OEv (E := E) v := fun i => by
    have h2 : Tendsto (fun N : ℕ => (g : Fv F v) ^ N • c i) atTop (𝓝 ((0 : Fv F v) • c i)) :=
      ht.smul_const (c i)
    rw [zero_smul] at h2
    exact h2 ((PI.LocMassTypU.isOpen_oev (E := E) (v := v)).mem_nhds (PI.LocMassTypU.oev_zero (E := E) (v := v)))
  exact (Filter.eventually_all.mpr hev).exists
end PI.LocMassTypM
