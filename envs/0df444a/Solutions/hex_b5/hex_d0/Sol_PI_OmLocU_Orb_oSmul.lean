-- Prove2me | solution 1 for PI.OmLocU.Orb.oSmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:24:04.766326+00:00
-- url     : https://prove2.me/submissions/a1f17720-5a96-47b3-8287-af8f0983eaa8

import Mathlib
import Definitions.hex_16.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OrbAllOfOrthoB
import Definitions.hex_6a.hex_f1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_GenSmulMem
import Theorems.hex_38.hex_91.Thm_PI_OmLocU_Orb_gen_smul_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.Orb
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
namespace PI.OmLocU.Orb
theorem _root_.solution : OSmul v Λ := by
  intro hL c hc x hx
  induction hc using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨b, -, rfl⟩ := hz
    exact gen_smul_mem v Λ hL b x hx
  | zero => rw [zero_smul]; exact Submodule.zero_mem _
  | add c c' _ _ hc hc' => rw [add_smul]; exact Submodule.add_mem _ hc hc'
  | smul r c _ hc => rw [smul_assoc]; exact Submodule.smul_mem _ r hc
end PI.OmLocU.Orb
