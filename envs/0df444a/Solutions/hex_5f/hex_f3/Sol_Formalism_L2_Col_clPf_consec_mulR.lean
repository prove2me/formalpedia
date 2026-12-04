-- Prove2me | solution 1 for Formalism.L2.Col.clPf_consec_mulR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:32:38.331993+00:00
-- url     : https://prove2.me/submissions/efffcb66-43c2-4f6f-81fa-351ecd6d7d91

import Definitions.hex_dc.hex_b5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhi
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fe.hex_f2.Thm_Formalism_L2_Th1_A_CubeR_mem_range
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
section ClPfNat
variable {k₀ rS r t : ℕ}
end ClPfNat
section ClPfCore
variable {k : Type} [CommRing k] {k₀ rS r t : ℕ}
private theorem ob2Beta_consecutive_no_between (hr : k₀ + rS < r) {p u : ℕ} (hp1 : p + 1 < r)
    (hcons : symIdx k₀ rS (p + 1) = symIdx k₀ rS p + 1 ∨ p + 1 = k₀ + rS)
    (h1 : betaExponentOfRanks k₀ rS r t p ≤ betaExponentOfRanks k₀ rS r t u) (h3 : ¬ (p + 1 = k₀ + rS ∧ u < k₀))
    (h2 : betaExponentOfRanks k₀ rS r t u ≤ betaExponentOfRanks k₀ rS r t (p + 1)) (hu1 : u ≠ p) (hu2 : u ≠ p + 1) : False := by
  have h0 := Nat.zero_le ((u - r) / t)
  have h0' := Nat.zero_le ((p - r) / t)
  have h0'' := Nat.zero_le ((p + 1 - r) / t)
  unfold betaExponentOfRanks at h1 h2
  rcases hcons with hc | hc
  · unfold symIdx at h1 h2 hc
    split_ifs at h1 h2 hc <;> omega
  · unfold symIdx at h1 h2
    split_ifs at h1 h2 <;> omega
end ClPfCore
end Formalism.L2.Col
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {k : Type} [CommRing k] {k₀ rS r t : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hr : k₀ + rS < r) {N A : ℕ} (hrA : r ≤ A) (hAN : A ≤ N) {X K : ℕ → ℕ → k}
    (hX : clPfPat k₀ rS r t N A X) (hK : clPfPat k₀ rS r t A A K) {p : ℕ} (hp1 : p + 1 < r)
    (hcons : symIdx k₀ rS (p + 1) = symIdx k₀ rS p + 1 ∨ p + 1 = k₀ + rS) :
    clPfMul A X K p (p + 1) = X p (p + 1) + K p (p + 1) := by
  unfold clPfPat at hX hK
  unfold clPfMul
  have hpA : p < A := by omega
  have hp1A : p + 1 < A := by omega
  rw [Finset.sum_eq_add_of_mem p (p + 1) (Finset.mem_range.mpr hpA) (Finset.mem_range.mpr hp1A) (by omega)]
  · rw [hX.1 p (by omega), hK.1 (p + 1) hp1]
    ring
  · intro u hu hne
    rw [Finset.mem_range] at hu
    by_contra h0
    have h0' : X p u * K u (p + 1) ≠ 0 := h0
    have a1 := hX.2 p u (by omega) hu (Ne.symm hne.1) (left_ne_zero_of_mul h0')
    have a2 := hK.2 u (p + 1) hu hp1A hne.2 (right_ne_zero_of_mul h0')
    exact ob2Beta_consecutive_no_between hr hp1 hcons a1.2.1 a2.2.2 a2.2.1 hne.1 hne.2
end Formalism.L2.Col
