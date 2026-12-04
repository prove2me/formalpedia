-- Prove2me | solution 1 for Formalism.L2.Col.allowed_beta_contradiction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:40:03.032531+00:00
-- url     : https://prove2.me/submissions/f251723d-33d0-422c-af24-f624485dbdee

import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
namespace Formalism.L2.Col
theorem _root_.solution {k₀ m t rS N p p' : ℕ} (hm : m = 2 * rS + 2) (hall : ocbAllow k₀ m t N p p')
    (hlt : betaExponentOfRanks k₀ rS (k₀ + m - 1) t p' < betaExponentOfRanks k₀ rS (k₀ + m - 1) t p) : False := by
  have h1 := Nat.zero_le ((p - (k₀ + m - 1)) / t)
  have h2 := Nat.zero_le ((p' - (k₀ + m - 1)) / t)
  unfold ocbAllow at hall
  unfold betaExponentOfRanks symIdx at hlt
  split_ifs at hall hlt <;> omega
end Formalism.L2.Col
