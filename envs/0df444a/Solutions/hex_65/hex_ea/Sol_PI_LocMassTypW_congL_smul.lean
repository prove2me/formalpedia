-- Prove2me | solution 1 for PI.LocMassTypW.congL_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:28:23.50614+00:00
-- url     : https://prove2.me/submissions/65985b64-dc52-4a64-871c-444fc3b5e177

import Definitions.hex_a6.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_StepW
import Definitions.hex_fa.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_ColumnAdditionFixesTranspose
import Theorems.hex_7a.hex_78.Thm_PI_LocMassTypW_smul_apply_lin
import Theorems.hex_b4.hex_b8.Thm_PI_LocMassTypW_locF_smul
import Theorems.hex_85.hex_7b.Thm_PI_LocMassTypW_gm_lin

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
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
  (Λ : Set (Fin n → E))
variable {σ J v Λ}
namespace PI.LocMassTypW
theorem _root_.solution {g : ℕ} {r : ℕ} {k : HA (Fv F v) σ J} (hk : k ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v)
    {X X' : TupV (E := E) v n (r + 1)} (h : CongL (Λ := Λ) g X X') : CongL (Λ := Λ) g (k • X) (k • X') := by
  intro a
  rw [locF_smul, locF_smul, smul_apply_lin, smul_apply_lin, ← map_sub]
  exact gm_lin hk (h a)
end PI.LocMassTypW
