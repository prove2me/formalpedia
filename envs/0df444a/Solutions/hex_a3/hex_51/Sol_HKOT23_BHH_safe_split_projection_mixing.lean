-- Prove2me | solution 1 for HKOT23.BHH.safe_split_projection_mixing
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:12:56.011002+00:00
-- url     : https://prove2.me/submissions/4c546b95-6312-486f-8a1e-72e55c4fc1dc

import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_f1.hex_1e.Def_HKOT23Verified_HKOT23BHHSplitFrameMixing
import Definitions.hex_b6.hex_54.Def_HKOT23Verified_HKOT23BHHWindowBudget
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_3d.hex_4d.Thm_HKOT23_BHH_projection_product_replacement
import Theorems.hex_25.hex_8e.Thm_HKOT23_BHH_safeMixingWindow_bounds
import Theorems.hex_0d.hex_ce.Thm_HKOT23_BHH_safe_split_frame_product_budget
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
attribute [local instance] HKOT23.BHH.splitChainNormed
attribute [local instance] HKOT23.BHH.splitChainInner
attribute [local instance] HKOT23.BHH.splitChainComplete
section
set_option autoImplicit false

namespace HKOT23.BHH



/-- Nested orthogonal projections supply the contraction hypothesis used
in the replacement estimate, without assuming that bound separately. -/
theorem nested_projection_difference_norm {A : Type*} [CStarAlgebra A]
    {Q R : A} (hQ : IsStarProjection Q) (hR : IsStarProjection R)
    (hQR : Q*R=R) : ‖Q-R‖ ≤ 1 := by
  exact (hR.sub_of_mul_eq_right hQ hQR).norm_le _

end HKOT23.BHH

end
section
set_option autoImplicit false

namespace HKOT23.BHH

theorem safeMixingWindow_moment_margin {r : ℕ} (hr : 0 < r) :
    2*r^2 ≤ 2^safeMixingWindow r := by
  have hp := (safeMixingWindow_bounds hr).2.2
  have h23 : r^2 ≤ r^3 := pow_le_pow_right' (by omega : 1 ≤ r) (by omega)
  nlinarith





end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open InnerProductSpace
attribute [local instance] HKOT23.BHH.splitChainNormed
attribute [local instance] HKOT23.BHH.splitChainInner
attribute [local instance] HKOT23.BHH.splitChainComplete

theorem solution {r : ℕ} (hr : 0 < r)
    (n : ℕ) (hn : HKOT23.BHH.safeMixingWindow r-1 ≤ n)
    (P Q R : HKOT23.BHH.SplitChainSpace ((Fin r → Fin 2) × (Fin r → Fin 2)) n (HKOT23.BHH.safeMixingWindow r) →L[ℂ]
      HKOT23.BHH.SplitChainSpace ((Fin r → Fin 2) × (Fin r → Fin 2)) n (HKOT23.BHH.safeMixingWindow r))
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hR : IsStarProjection R)
    (hQR : Q*R=R)
    (hPX : ‖P-HKOT23.BHH.splitLocalFrame (HKOT23.BHH.permutationVector 2 r) n (HKOT23.BHH.safeMixingWindow r)‖ ≤
      (r:ℝ)^2/(2:ℝ)^HKOT23.BHH.safeMixingWindow r)
    (hQY : ‖Q-HKOT23.BHH.splitPrefixFrame (HKOT23.BHH.permutationVector 2 r) n (HKOT23.BHH.safeMixingWindow r)‖ ≤
      (r:ℝ)^2/(2:ℝ)^HKOT23.BHH.safeMixingWindow r)
    (hRZ : ‖R-HKOT23.BHH.splitGlobalFrame (HKOT23.BHH.permutationVector 2 r) n (HKOT23.BHH.safeMixingWindow r)‖ ≤
      (r:ℝ)^2/(2:ℝ)^HKOT23.BHH.safeMixingWindow r) :
    ‖P*(Q-R)‖ ≤ 1/(2*Real.sqrt (HKOT23.BHH.safeMixingWindow r)) := by
  have hδ : (r:ℝ)^2/(2:ℝ)^HKOT23.BHH.safeMixingWindow r ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    have h := HKOT23.BHH.safeMixingWindow_moment_margin hr
    have hh : r^2 ≤ 2^HKOT23.BHH.safeMixingWindow r := by omega
    exact_mod_cast hh
  have hreplace := HKOT23.BHH.projection_product_replacement P Q R
    (HKOT23.BHH.splitLocalFrame (HKOT23.BHH.permutationVector 2 r) n (HKOT23.BHH.safeMixingWindow r))
    (HKOT23.BHH.splitPrefixFrame (HKOT23.BHH.permutationVector 2 r) n (HKOT23.BHH.safeMixingWindow r))
    (HKOT23.BHH.splitGlobalFrame (HKOT23.BHH.permutationVector 2 r) n (HKOT23.BHH.safeMixingWindow r))
    ((r:ℝ)^2/(2:ℝ)^HKOT23.BHH.safeMixingWindow r) hδ (hP.norm_le _)
    (HKOT23.BHH.nested_projection_difference_norm hQ hR hQR) hPX hQY hRZ
  have hbudget := HKOT23.BHH.safe_split_frame_product_budget hr n hn
  exact hreplace.trans (by simpa only [mul_div_assoc] using hbudget)
