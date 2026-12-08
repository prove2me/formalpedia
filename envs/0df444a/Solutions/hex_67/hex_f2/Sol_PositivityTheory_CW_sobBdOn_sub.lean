-- Prove2me | solution 1 for PositivityTheory.CW.sobBdOn_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:03:41.224692+00:00
-- url     : https://prove2.me/submissions/2224dedf-0146-40ff-a0e6-9232539a3eac

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_00.hex_64.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CasselmanWallachAdm
import Definitions.hex_bb.hex_77.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CasselmanWallachLift
import Definitions.hex_cc.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClosedImageOfSobolevLower
import Definitions.hex_e5.hex_3d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_CasselmanWallachAdmissible
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b0.hex_45.Thm_GlobalTheory_TypeSum_sobNorm_append
import Theorems.hex_70.hex_0e.Thm_GlobalTheory_TypeSum_sobNorm_nonneg
import Theorems.hex_13.hex_8c.Thm_GlobalTheory_TypeSum_words_append


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.CW
namespace PositivityTheory.CW
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Mx n → (H →L[ℂ] H)} {E : Type} [AddCommGroup E] [Module ℂ E] {P : H → Prop} {p : ℕ → Seminorm ℂ E}
    {T T' : H →ₗ[ℂ] E} (h : SobBdOn ε σ P p T) (h' : SobBdOn ε σ P p T') : SobBdOn ε σ P p (T - T') := by
  intro i
  obtain ⟨S, C, hS, hC⟩ := h i
  obtain ⟨S', C', hS', hC'⟩ := h' i
  refine ⟨S ++ S', |C| + |C'|, words_append hS hS', fun w hw => ?_⟩
  have e1 := hC w hw
  have e2 := hC' w hw
  rw [LinearMap.sub_apply, sobNorm_append]
  have := map_sub_le_add (p i) (T w) (T' w)
  have a := sobNorm_nonneg σ S w
  have b := sobNorm_nonneg σ S' w
  nlinarith [le_abs_self C, le_abs_self C', abs_nonneg C, abs_nonneg C', mul_nonneg (abs_nonneg C) b,
    mul_nonneg (abs_nonneg C') a, mul_le_mul_of_nonneg_right (le_abs_self C) a,
    mul_le_mul_of_nonneg_right (le_abs_self C') b]
end PositivityTheory.CW
