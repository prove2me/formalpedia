-- Prove2me | solution 1 for Formalism.L2.Col.clPf_diag_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:03:24.463995+00:00
-- url     : https://prove2.me/submissions/b59cec11-eb8e-41f9-a8b3-758e8694d1cf

import Definitions.hex_dc.hex_b5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhi
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
import Theorems.hex_c0.hex_87.Thm_Formalism_L2_Col_clPf_beta_inj
import Theorems.hex_ec.hex_13.Thm_Formalism_G_LogP_hX1
import Theorems.hex_fe.hex_f2.Thm_Formalism_L2_Th1_A_CubeR_mem_range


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
variable {k : Type} [CommRing k] {k₀ rS r t : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hr : k₀ + rS < r) {N : ℕ} (hrN : r ≤ N) {X Y : ℕ → ℕ → k} {p' : ℕ}
    (hX1 : ∀ p', p' < r → X p' p' = 1) (hY1 : ∀ p', p' < r → Y p' p' = 1)
    (hX : ∀ u, u < N → u ≠ p' → X p' u ≠ 0 → betaExponentOfRanks k₀ rS r t p' ≤ betaExponentOfRanks k₀ rS r t u)
    (hY : ∀ u, u < N → u ≠ p' → Y u p' ≠ 0 → betaExponentOfRanks k₀ rS r t u ≤ betaExponentOfRanks k₀ rS r t p') (hp' : p' < r) :
    clPfMul N X Y p' p' = 1 := by
  unfold clPfMul
  rw [Finset.sum_eq_single p']
  · rw [hX1 p' hp', hY1 p' hp', mul_one]
  · intro u hu hne
    rw [Finset.mem_range] at hu
    by_contra h0
    have h0' : X p' u * Y u p' ≠ 0 := h0
    exact hne (clPf_beta_inj hr hp' (le_antisymm (hY u hu hne (right_ne_zero_of_mul h0'))
      (hX u hu hne (left_ne_zero_of_mul h0'))))
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h
end Formalism.L2.Col
