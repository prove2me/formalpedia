-- Prove2me | solution 1 for Formalism.L2.Col.consecutive_beta_cases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:42:49.853177+00:00
-- url     : https://prove2.me/submissions/ac01a217-c4ec-4c2a-a465-00733ea87f2d

import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainOneB
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Theorems.hex_71.hex_fc.Thm_Formalism_L2_Col_symIndex_lt_iff
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le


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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {k₀ rS r t p px : ℕ} (hr : k₀ + rS < r) (hp1 : p + 1 < r)
    (hcons : symIdx k₀ rS (p + 1) = symIdx k₀ rS p + 1 ∨ p + 1 = k₀ + rS)
    (h1 : betaExponentOfRanks k₀ rS r t p ≤ betaExponentOfRanks k₀ rS r t px) (h2 : betaExponentOfRanks k₀ rS r t px ≤ betaExponentOfRanks k₀ rS r t (p + 1)) :
    px = p ∨ px = p + 1 ∨ (px < k₀ ∧ p + 1 = k₀ + rS) := by
  unfold betaExponentOfRanks at h1 h2
  rw [if_pos (show p < r by omega)] at h1
  rw [if_pos hp1] at h2
  by_cases hx : px < r
  · rw [if_pos hx] at h1 h2
    unfold symIdx at h1 h2 hcons
    split_ifs at h1 h2 hcons <;> omega
  · rw [if_neg hx] at h2
    have h3 := (symIndex_lt_iff hr.le).2 hp1
    have h4 := Nat.le_add_right r ((px - r) / t)
    omega
end Formalism.L2.Col
