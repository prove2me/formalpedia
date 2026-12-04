-- Prove2me | solution 1 for P2M_Formalism_L2_KerInert_RepFrame_sum4__cbfbb7edbb05
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:18.651495+00:00
-- url     : https://prove2.me/submissions/569ad43d-0031-4b03-99a4-28c00425a774

import Definitions.hex_c1.hex_11.Def_Formalism_LocalToGlobal_InertKernelTheory_FrameLatMap
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_ee.hex_83.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrame
import Theorems.hex_0d.hex_25.Thm_Formalism_L2_KerInert_RepFrame_sum4
import Theorems.hex_69.hex_c9.Thm_Formalism_L2_G_Pend_mAt_mul
import Theorems.hex_50.hex_f8.Thm_Formalism_L2_KerInert_IntegralOrthonormalChange_sum4
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepFrame
open Formalism.MainNotions.FormalGroupSystem
open Formalism.L2.G.Pend (k0ToC wittFractionAlgebraCp Frm invF zOfX tw mAt rank_eq mAt_mul Pi Qi)
variable {S : Type} [CommSemiring S] {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
namespace Formalism.L2.KerInert.RepFrame
theorem _root_.solution (A : α → S) (B : β → S) (P : α → γ → S) (Q : β → δ → S) (z : γ → δ → S) :
    ∑ b, ∑ a, B b * A a * ∑ c, ∑ d, P a c * Q b d * z c d =
      ∑ c, ∑ d, (∑ b, B b * Q b d) * (∑ a, P a c * A a) * z c d := by
  have h := sum4 A B P Q z
  calc _ = ∑ b, ∑ a, A a * B b * ∑ c, ∑ d, P a c * Q b d * z c d :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [mul_comm (B b)]
    _ = _ := h
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by
        rw [mul_comm (∑ a, A a * P a c)]
        congr 2
        · exact Finset.sum_congr rfl fun b _ => mul_comm _ _
        · exact Finset.sum_congr rfl fun a _ => mul_comm _ _
end Formalism.L2.KerInert.RepFrame
