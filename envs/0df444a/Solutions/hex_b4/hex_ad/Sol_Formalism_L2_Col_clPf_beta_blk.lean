-- Prove2me | solution 1 for Formalism.L2.Col.clPf_beta_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:47:33.633526+00:00
-- url     : https://prove2.me/submissions/81fde8ca-b872-4ec8-8c1d-4d205be899c4

import Definitions.hex_dc.hex_b5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhi
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
import Theorems.hex_db.hex_2d.Thm_Formalism_L2_Col_clPf_beta_of_ge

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
variable {k₀ rS r t : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hr : k₀ + rS < r) (ht : 0 < t) {i u : ℕ} (h : betaExponentOfRanks k₀ rS r t u = r + i) :
    r + i * t ≤ u ∧ u < r + i * t + t := by
  by_cases hu : u < r
  · exfalso
    unfold betaExponentOfRanks symIdx at h
    split_ifs at h <;> omega
  · rw [clPf_beta_of_ge (by omega)] at h
    have hd : (u - r) / t = i := by omega
    have h1 := Nat.div_add_mod (u - r) t
    rw [hd, Nat.mul_comm] at h1
    have h2 := Nat.mod_lt (u - r) ht
    omega
end Formalism.L2.Col
