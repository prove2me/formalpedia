-- Prove2me | solution 1 for Formalism.MainNotions.G.GramWindowAlt.bnd_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:32:13.881839+00:00
-- url     : https://prove2.me/submissions/67fbebe7-fe9c-4170-937a-5a7fdb730f97

import Definitions.hex_2f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_LvlDef
import Definitions.hex_f5.hex_91.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_GramWindow2Proved
import Definitions.hex_46.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_FinPosEqCast
import Definitions.hex_de.hex_c1.Def_Formalism_MahlerMeasure_FinalM
import Definitions.hex_a0.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_NormFockLe
import Theorems.hex_59.hex_70.Thm_Formalism_MainNotions_G_GramWindowAlt_one_le_p
import Theorems.hex_b0.hex_1a.Thm_Formalism_MainNotions_G_GramWindowAlt_bnd_pow_iff
import Theorems.hex_c2.hex_b2.Thm_Formalism_GM_M_PhiIntegrality_bnd_mono
import Theorems.hex_cb.hex_3a.Thm_Formalism_GM_projectorIntegral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.GM Formalism.GM.M.PhiIntegrality
variable {p : ℕ} [hp : Fact p.Prime] {σ : Type} {r : ℕ}
namespace Formalism.MainNotions.G.GramWindowAlt
theorem _root_.solution (w e : Fin r → σ) (hw : Function.Injective w) (he : Function.Injective e) (hwe : ∀ c d, w c ≠ e d)
    (hr : 1 ≤ r) (o n z Λ : ℕ) (hΛ : Nat.log p (o + n + r + z) + 1 ≤ Λ) (k : ℕ) (u : MvPolynomial σ ℚ_[p])
    (hu : Bnd ((p : ℝ) ^ k) u) : Bnd ((p : ℝ) ^ (k + (r + 1) * Λ)) (tiePhi w e o n z u) := by
  have h1 := (bnd_pow_iff k u).1 hu
  have h2 := Formalism.GM.projectorIntegral p σ r w e hw he hwe hr o n z _ h1
  rw [map_smul, smul_smul, ← pow_add] at h2
  refine bnd_mono ((bnd_pow_iff _ _).2 h2) (pow_le_pow_right₀ one_le_p ?_)
  have := Nat.mul_le_mul_left (r + 1) hΛ
  omega
end Formalism.MainNotions.G.GramWindowAlt
