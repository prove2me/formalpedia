-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.R1.det_ne_of_totPos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:40:00.141767+00:00
-- url     : https://prove2.me/submissions/4350898a-728c-4381-9b53-947a50947589

import Definitions.hex_85.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GramComb
import Definitions.hex_2f.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DetNeOfTotPos
import Theorems.hex_a6.hex_fb.Thm_Formalism_L2_SG_Pf_Cnt_R1_emb_G
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R1
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : Formalism.BasicNotions.D7)
namespace Formalism.L2.SG.Pf.Cnt.R1
theorem _root_.solution {T T' : ℕ} (Z : MatZ D) (hP : Formalism.MainNotions.S.LocalSplitGroups.TotPos (GZ (T : D.host.E) (T' : D.host.E) Z)) :
    Z.det ≠ 0 := by
  intro h0
  have : Nonempty D.what₂.Tau := Fintype.card_pos_iff.1 (by
    rw [D.what₂.card_Tau]; unfold Formalism.BasicNotions.Ranks.f Formalism.BasicNotions.Ranks.n; positivity)
  obtain ⟨τ⟩ := this
  have h1 := hP τ
  rw [emb_G D Z, Complex.ofReal_re, h0, map_zero, Complex.normSq_zero, zero_sub] at h1
  have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) T) (Nat.cast_nonneg (α := ℝ) T'))
    (Complex.normSq_nonneg (D.host.emb (D.eTau τ) (leadMinorE Z D.R.rS)))
  linarith
end Formalism.L2.SG.Pf.Cnt.R1
