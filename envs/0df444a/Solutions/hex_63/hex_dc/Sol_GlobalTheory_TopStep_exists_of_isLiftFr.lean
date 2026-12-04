-- Prove2me | solution 1 for GlobalTheory.TopStep.exists_of_isLiftFr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:15:53.378258+00:00
-- url     : https://prove2.me/submissions/ad6f292a-147e-4b47-a5e5-3f648c1ffcd0

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Theorems.hex_06.hex_8c.Thm_GlobalTheory_TopStep_redGL_passFr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.TopStep
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace GlobalTheory.TopStep
theorem _root_.solution {d : Deco E n ST SG} {w : SG} {f f' : Sp E n ≃ₗ[E] Sp E n}
    (hf : IsLiftFr d w f) (hf' : IsLiftFr d w f') : ∃ κ : GLint E n w.1, redGL n w.1 κ = 1 ∧ f = f' * κ.1 := by
  have hf'' : IsLiftFr (d.act 1 1) w f' := by rwa [Deco.act_one]
  refine ⟨passFr 1 1 hf hf'', redGL_passFr 1 1 hf hf'', ?_⟩
  show f = f' * (f'⁻¹ * 1 * f)
  group
end GlobalTheory.TopStep
