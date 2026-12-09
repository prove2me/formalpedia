-- Prove2me | solution 1 for Formalism.L2.Col.twPsiQ_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T17:37:46.704655+00:00
-- url     : https://prove2.me/submissions/ff4afa58-9691-4b03-b667-0a6f16f55580

import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Definitions.hex_07.hex_42.Def_Formalism_LocalToGlobal_Columns_ChainTwPsi
import Theorems.hex_7f.hex_a0.Thm_Formalism_L2_Col_twDvd_of_intAt
import Theorems.hex_80.hex_90.Thm_Formalism_L2_Col_twZeta_zpow_congr
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_fc.hex_15.Thm_Formalism_L2_Col_ciIntAt_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {P : HeightOneSpectrum (𝓞 X.E)}
variable {σ₀ : X.K →+* ℂ} {xi0 : X.E} {D : ℕ}
open Classical
namespace Formalism.L2.Col
theorem _root_.solution (hz : σ₀ (twZeta σ₀ (qOf P ^ D)) = Complex.exp (2 * Real.pi * Complex.I / ((qOf P ^ D : ℕ) : ℂ)))
    (hq : (qOf P).Prime) {a : X.E} (ha : IntAt P ((qOf P : X.E) ^ D * a)) {b : ℤ}
    (hb : IntAt P (xi0 * a - (b : X.E) / (qOf P : X.E) ^ D)) :
    twPsiQ σ₀ xi0 P D a = twZeta σ₀ (qOf P ^ D) ^ b := by
  have hex : ∃ b : ℤ, IntAt P ((qOf P : X.E) ^ D * a) ∧ IntAt P (xi0 * a - (b : X.E) / (qOf P : X.E) ^ D) := ⟨b, ha, hb⟩
  unfold twPsiQ
  rw [dif_pos hex]
  have hc := hex.choose_spec.2
  apply twZeta_zpow_congr hz hq
  apply twDvd_of_intAt hq D
  have e : ((hex.choose - b : ℤ) : X.E) / (qOf P : X.E) ^ D =
      (xi0 * a - (b : X.E) / (qOf P : X.E) ^ D) - (xi0 * a - (hex.choose : X.E) / (qOf P : X.E) ^ D) := by
    push_cast
    ring
  rw [e]
  exact ciIntAt_sub hb hc
end Formalism.L2.Col
