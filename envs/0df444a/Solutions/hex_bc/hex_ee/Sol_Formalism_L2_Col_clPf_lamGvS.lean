-- Prove2me | solution 1 for Formalism.L2.Col.clPf_lamGvS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:48:22.273669+00:00
-- url     : https://prove2.me/submissions/6e385c60-5a90-4074-bee5-f3b3af9f4466

import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
import Definitions.hex_5d.hex_8d.Def_Formalism_LocalToGlobal_Columns_OcbTIntOfStab
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Definitions.hex_e2.hex_ce.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiPf
import Theorems.hex_e2.hex_e8.Thm_Formalism_L2_Col_clPf_unitV
import Theorems.hex_04.hex_0c.Thm_Formalism_L2_Col_redP_det
import Theorems.hex_d8.hex_c8.Thm_Formalism_L2_Col_reduction_sum_superdiagonal
import Theorems.hex_fe.hex_f2.Thm_Formalism_L2_Th1_A_CubeR_mem_range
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
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) {k₀ r t J : ℕ} (hkr : k₀ < r)
    (M : ℕ → ℕ → E) (hM : ∀ p p', p < r + J * t → p' < r + J * t → IntAt P (M p p')) :
    LocE.lamGvS ψ₀ χ k₀ r t J M = clPfLam ψ₀ χ k₀ r t J (fun p p' => redP P (M p p')) := by
  unfold LocE.lamGvS clPfLam clPfS
  rw [reduction_sum_superdiagonal hkr M fun p hp => hM p (p + 1) (by omega) (by omega)]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have hit : r + i * t + t ≤ r + J * t := by
    have : (i + 1) * t ≤ J * t := Nat.mul_le_mul_right t hi'
    rw [Nat.add_mul, one_mul] at this
    omega
  rw [clPf_unitV, redP_det (Matrix.of fun s s' : Fin t => M (r + i * t + s.1) (r + i * t + s'.1))
    fun s s' => hM _ _ (by have := s.2; omega) (by have := s'.2; omega)]
  rfl
end Formalism.L2.Col
