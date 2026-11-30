-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.ev_kLow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:41:54.943872+00:00
-- url     : https://prove2.me/submissions/87faddbb-9b47-4e8e-84d2-e73e87f7f792

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_46.hex_07.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_DetMulEqSumProdMulDetSubmatrix
import Definitions.hex_57.hex_58.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExponentInequalityNondegenerateMid
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Theorems.hex_18.hex_5d.Thm_Formalism_MainNotions_BridgeLemma_d_one_le_L
import Theorems.hex_8d.hex_8c.Thm_Formalism_MainNotions_BridgeLemma_d_CkLow_pos
import Theorems.hex_cd.hex_a5.Thm_Formalism_MainNotions_BridgeLemma_ev_L
import Theorems.hex_c0.hex_6a.Thm_Formalism_MainNotions_FamP_params_CkLow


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
variable {eps : ℝ} (Fm : FamP eps) (C1 : ℝ) (X : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i))
  (Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word),
    LoopTie (Fm.D x i) (Fm.L x i) (X x hx i) u u' C1)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (K : ℝ) : ∃ x0 : ℝ, Fm.x1 < x0 ∧ ∀ x ≥ x0, ∀ i : Fm.Ix x,
    K * ((Fm.D x i).R.m : ℝ) ^ 5 * (Fm.D x i).R.f * (Fm.L x i).sc.L ≤ (Fm.D x i).R.k := by
  obtain ⟨x0, h0, H⟩ := ev_L Fm (K / Fm.CkLow)
  refine ⟨x0, h0, fun x hx i => ?_⟩
  have hx1 : Fm.x1 < x := lt_of_lt_of_le h0 hx
  have h := (Fm.params x hx1 i).k_low
  rw [Fm.params_CkLow] at h
  have hL : K ≤ Fm.CkLow * (Fm.L x i).sc.L := by
    have := H x hx i
    rwa [div_le_iff₀ (d_CkLow_pos Fm), mul_comm] at this
  have hL1 := d_one_le_L (Fm.D x i) (Fm.L x i)
  have e : (Fm.L x i).sc.x ^ (Fm.L x i).sc.eps = (Fm.L x i).sc.L := rfl
  rw [e] at h
  have hp : 0 ≤ ((Fm.D x i).R.m : ℝ) ^ 5 * (Fm.D x i).R.f * (Fm.L x i).sc.L := by positivity
  have h2 := mul_le_mul_of_nonneg_right hL hp
  have e5 : ((Fm.D x i).R.m : ℝ) ^ LevelStarExponents.jG = ((Fm.D x i).R.m : ℝ) ^ 5 := rfl
  rw [e5] at h
  nlinarith
end Formalism.MainNotions.BridgeLemma
