-- Prove2me | solution 1 for PI.LocMassTypW.kgv_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:54:34.08002+00:00
-- url     : https://prove2.me/submissions/1b9ef54b-aba8-404f-bdc6-2f69682e21f5

import Definitions.hex_6a.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxGrp
import Definitions.hex_0b.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxAbs
import Definitions.hex_39.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_IsTopRingTens
import Definitions.hex_61.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxStep
import Theorems.hex_f8.hex_69.Thm_PI_LocMassTypW_kgv_iff
import Theorems.hex_43.hex_b4.Thm_PI_LocMassTypW_kv_inv
import Theorems.hex_57.hex_f3.Thm_PI_LocMassTypW_kv_lat
import Theorems.hex_9f.hex_66.Thm_PI_LocMassTypW_kv_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory NumberField
  IsDedekindDomain
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {v : HeightOneSpectrum (𝓞 F)}
  {Λ : Set (Fin n → E)}
namespace PI.LocMassTypW
theorem _root_.solution {g : ℕ} {s κ : HA (Fv F v) σ J} (hs : s ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v)
    (h : κ ∈ Formalism.L2.SG.TypedSets.Kgv σ J Λ g v) : s⁻¹ * κ * s ∈ Formalism.L2.SG.TypedSets.Kgv σ J Λ g v := by
  rw [kgv_iff] at *
  refine ⟨kv_mul (kv_mul (kv_inv hs) h.1) hs, fun w hw => ?_⟩
  obtain ⟨z, hz, hze⟩ := h.2 _ (kv_lat hs hw)
  refine ⟨lin (Fv F v) σ J s⁻¹ z, kv_lat (kv_inv hs) hz, ?_⟩
  have e : lin (Fv F v) σ J (s⁻¹ * κ * s) w - w =
      lin (Fv F v) σ J s⁻¹ (lin (Fv F v) σ J κ (lin (Fv F v) σ J s w) - lin (Fv F v) σ J s w) := by
    rw [map_sub, lin_inv_lin, lin_mul, lin_mul]
  rw [e, hze, map_smul]
end PI.LocMassTypW
