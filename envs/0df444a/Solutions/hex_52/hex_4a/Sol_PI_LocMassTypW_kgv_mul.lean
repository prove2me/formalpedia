-- Prove2me | solution 1 for PI.LocMassTypW.kgv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:56:26.995798+00:00
-- url     : https://prove2.me/submissions/68cbdd0c-99ff-4105-87bc-d2cd85d355ff

import Definitions.hex_6a.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxGrp
import Definitions.hex_0b.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxAbs
import Definitions.hex_39.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_IsTopRingTens
import Definitions.hex_61.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxStep
import Theorems.hex_f8.hex_69.Thm_PI_LocMassTypW_kgv_iff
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
theorem _root_.solution {g : ℕ} {κ κ' : HA (Fv F v) σ J} (h : κ ∈ Formalism.L2.SG.TypedSets.Kgv σ J Λ g v)
    (h' : κ' ∈ Formalism.L2.SG.TypedSets.Kgv σ J Λ g v) : κ * κ' ∈ Formalism.L2.SG.TypedSets.Kgv σ J Λ g v := by
  rw [kgv_iff] at *
  refine ⟨kv_mul h.1 h'.1, fun w hw => ?_⟩
  obtain ⟨z', hz', hz'e⟩ := h'.2 w hw
  obtain ⟨z, hz, hze⟩ := h.2 w hw
  refine ⟨lin (Fv F v) σ J κ z' + z, Submodule.add_mem _ (kv_lat h.1 hz') hz, ?_⟩
  have e : lin (Fv F v) σ J (κ * κ') w - w =
      lin (Fv F v) σ J κ (lin (Fv F v) σ J κ' w - w) + (lin (Fv F v) σ J κ w - w) := by
    rw [lin_mul, map_sub]; abel
  rw [e, hz'e, hze, map_smul, smul_add]
end PI.LocMassTypW
