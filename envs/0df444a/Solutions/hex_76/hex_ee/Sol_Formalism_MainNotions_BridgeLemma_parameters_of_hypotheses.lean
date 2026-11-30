-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.parameters_of_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:15:04.856997+00:00
-- url     : https://prove2.me/submissions/888f7a91-fea2-45ce-92e9-12ee64d64a28

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_46.hex_07.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_DetMulEqSumProdMulDetSubmatrix
import Definitions.hex_57.hex_58.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExponentInequalityNondegenerateMid
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Theorems.hex_18.hex_5d.Thm_Formalism_MainNotions_BridgeLemma_d_one_le_L
import Theorems.hex_3d.hex_d9.Thm_Formalism_MainNotions_BridgeLemma_d_log_b
import Theorems.hex_e9.hex_b6.Thm_Formalism_MainNotions_BridgeLemma_d_two_le_b
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (large₂ : SizeData₂ D)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {C' Cl Cg cb Cu cT CT C0 C K₀ : ℝ} (h : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0)
    (u : D.what₂.Word) (hm : 4 ≤ D.R.m) (hCl : 1 ≤ Cl) (hCT : CT ≤ C) (hG : large₂.CGam ≤ C)
    (hK : K₀ * (D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L ≤ D.R.k) :
    LatticeSumBounds.Params C K₀ D.R.k D.R.m D.R.f large₂.sc.b (gg D) D.host.v (NT D u) (GamS D large₂) := by
  obtain ⟨_, _, _, h4, _, _, _, _, _, _, h11, h12, _, h14, _, _, _, _, h19, _, _, _, h23, _, _⟩ := h.1
  have h4' : D.R.f ≤ D.R.k := h4
  have h11' : Real.log D.host.rdE ≤ large₂.sc.L / Cl := h11
  have h12' : ((D.R.k : ℝ) * large₂.sc.b) ^ 8 ≤ (D.host.g 0 : ℝ) := h12
  have h14' : ((D.R.k : ℝ) * large₂.sc.b) ^ 8 ≤ (D.host.g 1 : ℝ) := h14
  have h19' : 1 ≤ D.host.v := h19
  have h23' : Tr D u ≤ large₂.sc.b ^ (CT * (D.R.m : ℝ)) := (h23 u).2
  have hL := d_one_le_L D large₂
  have hb := d_two_le_b D large₂
  have hb1 : (1 : ℝ) ≤ large₂.sc.b := by linarith
  have hk1 : (1 : ℝ) ≤ D.R.k := by
    have := D.R.m_add_three_le_k
    exact_mod_cast (by omega : 1 ≤ D.R.k)
  have hkb : (1 : ℝ) ≤ (D.R.k : ℝ) * large₂.sc.b := by nlinarith
  have hkb8 : (1 : ℝ) ≤ ((D.R.k : ℝ) * large₂.sc.b) ^ 8 := one_le_pow₀ hkb
  have hT1 : (1 : ℝ) ≤ ((D.mem u).A.T : ℝ) := by exact_mod_cast (D.mem u).A.T_prime.one_lt.le
  refine ⟨hm, ?_, h4', hb, ?_, ?_, h19', ?_, ?_, ?_, ?_, ?_⟩
  · unfold Ranks.f Ranks.n; exact D.R.m_le_f
  · unfold gg; nlinarith
  · rw [d_log_b]; exact hK
  · have hrd : D.host.rdE = 2 * D.host.v := by unfold Host.v; ring
    have hrd0 : 0 < D.host.rdE := by rw [hrd]; linarith
    have h1 : Real.log D.host.rdE ≤ large₂.sc.L := h11'.trans (div_le_self (by linarith) hCl)
    have h2 : D.host.rdE ≤ large₂.sc.b := by
      unfold Scale.b
      rw [← Real.exp_log hrd0]; exact Real.exp_le_exp.2 h1
    linarith
  · unfold NT; exact one_le_pow₀ hT1
  · unfold NT
    have h1 : ((D.mem u).A.T : ℝ) ≤ large₂.sc.b ^ (C * (D.R.m : ℝ)) :=
      h23'.trans (Real.rpow_le_rpow_of_exponent_le hb1 (by gcongr))
    calc ((D.mem u).A.T : ℝ) ^ D.R.f ≤ (large₂.sc.b ^ (C * (D.R.m : ℝ))) ^ D.R.f := by gcongr
      _ = large₂.sc.b ^ (C * (D.R.m : ℝ) * D.R.f) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  · unfold GamS
    have := large₂.CGam_pos
    exact Real.one_le_exp (by positivity)
  · unfold GamS
    rw [d_log_b]
    exact Real.exp_le_exp.2 (by gcongr)
end Formalism.MainNotions.BridgeLemma
