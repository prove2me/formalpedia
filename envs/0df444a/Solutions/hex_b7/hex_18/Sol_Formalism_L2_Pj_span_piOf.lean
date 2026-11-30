-- Prove2me | solution 1 for Formalism.L2.Pj.span_piOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:57:26.583871+00:00
-- url     : https://prove2.me/submissions/a3635b3a-d788-41e2-b01f-b40cd5962b59

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_7c.hex_83.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthPins
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Theorems.hex_62.hex_41.Thm_Formalism_L2_Pj_span_eq_of_mul_bar
import Theorems.hex_1f.hex_c5.Thm_P2M_Formalism_L2_Pj_span_eq_of_mul_bar__f7e633123fd5
import Theorems.hex_4b.hex_7f.Thm_Formalism_L2_Pj_g_mem_halfI
import Theorems.hex_64.hex_d6.Thm_Formalism_L2_Pj_piOf_mem
import Theorems.hex_02.hex_0e.Thm_Formalism_L2_Pj_piOf_mul_barE
import Theorems.hex_de.hex_b6.Thm_Formalism_L2_Pj_bar_core
import Theorems.hex_22.hex_4c.Thm_Formalism_L2_Pj_level_M
import Theorems.hex_b1.hex_eb.Thm_Formalism_L2_Pj_Mb_eq
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_d0.hex_0b.Thm_Formalism_L2_Pj_PiHalf_coprime
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions
variable {D : D7}
namespace Formalism.L2.Pj
theorem _root_.solution (T : Core D) (h : LawsM T) (EX : ErrX D) (i : Fin 2) :
    Ideal.span {piOf T EX i} = halfI T i := by
  have hg : ((D.host.g 0 : ℕ) : 𝓞 D.host.E) * ((D.host.g 1 : ℕ) : 𝓞 D.host.E) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (D.host.g_prime 0).ne_zero) (Nat.cast_ne_zero.2 (D.host.g_prime 1).ne_zero)
  have hprod : (halfI T 0 * halfI T 1) * (halfI T 0 * halfI T 1).map (T.Q.H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) =
      Ideal.span {((D.host.g 0 : ℕ) : 𝓞 D.host.E) * ((D.host.g 1 : ℕ) : 𝓞 D.host.E)} := by
    rw [← Mb_eq T h, T.Q.l.prod, level_M T h, Nat.cast_mul]
  have hcop : (halfI T 0 * halfI T 1) ⊔ (halfI T 0 * halfI T 1).map (T.Q.H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) = ⊤ := by
    rw [← Mb_eq T h]; exact T.Q.l.coprime
  have hb : ∀ k : Fin 2, T.Q.H.bar ((D.host.g k : ℕ) : 𝓞 D.host.E) = ((D.host.g k : ℕ) : 𝓞 D.host.E) :=
    fun k => map_natCast _ _
  have hn : piOf T EX i * T.Q.H.bar (piOf T EX i) = ((D.host.g i : ℕ) : 𝓞 D.host.E) := by
    rw [bar_core]; exact piOf_mul_barE T EX i
  fin_cases i
  · exact span_eq_of_mul_bar T.Q.H.bar hg hprod hcop (g_mem_halfI T h 0) (g_mem_halfI T h 1) (hb 0) (hb 1)
      (piOf_mem T h EX 0) hn
  · exact span_eq_of_mul_bar' T.Q.H.bar hg hprod hcop (g_mem_halfI T h 0) (g_mem_halfI T h 1) (hb 0) (hb 1)
      (piOf_mem T h EX 1) hn
end Formalism.L2.Pj
