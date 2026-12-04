-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.CovB.mem_cLatIm_bb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:14:04.155209+00:00
-- url     : https://prove2.me/submissions/dfbf05d2-c207-464e-9c73-e777e71e2159

import Mathlib
import Definitions.hex_96.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MeasurablePinv
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_16.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolBR
import Definitions.hex_33.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ReImESymmAdd
import Theorems.hex_66.hex_bc.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_embS_add_conj
import Theorems.hex_a6.hex_9f.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_sqrtMinusD_ne
import Theorems.hex_e8.hex_e2.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_mem_cLatIm
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_1c.hex_8f.Thm_Formalism_HC_HostRaw_conj_sqd
import Theorems.hex_c2.hex_1c.Thm_Formalism_HC_HostRaw_mem_F_iff
import Theorems.hex_87.hex_3e.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_dI_ne_bot
import Theorems.hex_31.hex_a7.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_mem_inv_coe
import Theorems.hex_9d.hex_74.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_star_mem_inv
import Theorems.hex_81.hex_92.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_mem_F_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open MeasureTheory NumberField NumberField.mixedEmbedding Formalism.BasicNotions
open scoped ENNReal Classical
namespace Formalism.L2.SG.Pf.NcReal.JX.CovB
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX
open Formalism.L2.SG.NGCut.LeadingMinorIntegrality (dI mem_inv_coe dI_ne_bot star_mem_inv)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
local notation "FIE" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E
local notation "FIF" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.F)) D.host.F
private theorem conj_sqrtMinusD' : D.host.conj D.host.sqrtMinusD = -D.host.sqrtMinusD := by
  first
    | exact D.host.conj_sqd
    | exact Formalism.HC.HostRaw.conj_sqd _
    | exact Formalism.HC.HostRaw.conj_sqd
variable (X : HidaSetting D)
private theorem embS_coe_F_im_eq_zero (τ : D.what₂.Tau) (w : D.host.F) : (embS D τ (w : D.host.E)).im = 0 := by
  have hw : D.host.conj (w : D.host.E) = w := (mem_F_iff (w : D.host.E)).1 w.2
  have h := congrArg Complex.im (embS_add_conj τ (w : D.host.E))
  rw [hw, map_add, Complex.add_im, Complex.ofReal_im] at h
  linarith
private theorem embS_sqrtMinusD_re_eq_zero (τ : D.what₂.Tau) : (embS D τ D.host.sqrtMinusD).re = 0 := by
  have h := congrArg Complex.re (embS_add_conj τ D.host.sqrtMinusD)
  rw [conj_sqrtMinusD', add_neg_cancel, map_zero, Complex.zero_re, Complex.ofReal_re] at h
  linarith
end Formalism.L2.SG.Pf.NcReal.JX.CovB
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField NumberField.mixedEmbedding Formalism.BasicNotions
open scoped ENNReal Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.CovB
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX
open Formalism.L2.SG.NGCut.LeadingMinorIntegrality (dI mem_inv_coe dI_ne_bot star_mem_inv)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
local notation "FIE" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E
local notation "FIF" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.F)) D.host.F
variable (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.NcReal.JX.CovB
theorem _root_.solution (u : D.what₂.Word) (a : Fin D.R.rS) (y : InfinitePlace X.B.I.F → ℝ) :
    y ∈ cLat X u (Sum.inr (Sum.inr a)) ↔ ∃ x ∈ reLat X (bbF a), (fun v => x v * cIm X v) = y := by
  rw [mem_cLatIm]
  have hs := sqrtMinusD_ne (D := D)
  constructor
  · rintro ⟨t, ⟨ht, hc⟩, rfl⟩
    have hwF : t / D.host.sqrtMinusD ∈ D.host.F := by
      rw [mem_F_iff, map_div₀, hc, conj_sqrtMinusD', neg_div_neg_eq]
    refine ⟨reVHom X ⟨t / D.host.sqrtMinusD, hwF⟩, ?_, ?_⟩
    · show _ ∈ ((bbF a : Submodule (𝓞 D.host.F) D.host.F).toAddSubgroup).map (reVHom X)
      refine AddSubgroup.mem_map_of_mem _ ?_
      show D.host.sqrtMinusD * (t / D.host.sqrtMinusD) ∈ IIm a
      have e : D.host.sqrtMinusD * (t / D.host.sqrtMinusD) = t := by field_simp
      rw [e]
      exact ht
    · funext v
      have him : (embS D (X.pl v) (t / D.host.sqrtMinusD)).im = 0 := embS_coe_F_im_eq_zero (X.pl v) ⟨_, hwF⟩
      have hre : (embS D (X.pl v) D.host.sqrtMinusD).re = 0 := embS_sqrtMinusD_re_eq_zero (X.pl v)
      have e : t / D.host.sqrtMinusD * D.host.sqrtMinusD = t := by field_simp
      show (embS D (X.pl v) (t / D.host.sqrtMinusD)).re * (embS D (X.pl v) D.host.sqrtMinusD).im =
        (embS D (X.pl v) t).im
      conv_rhs => rw [← e, map_mul, Complex.mul_im]
      rw [him, hre]
      ring
  · rintro ⟨x, hx, rfl⟩
    have hx' : x ∈ ((bbF a : Submodule (𝓞 D.host.F) D.host.F).toAddSubgroup).map (reVHom X) := hx
    obtain ⟨w, hw, rfl⟩ := AddSubgroup.mem_map.1 hx'
    refine ⟨D.host.sqrtMinusD * (w : D.host.E), ⟨hw, ?_⟩, ?_⟩
    · rw [map_mul, conj_sqrtMinusD', (mem_F_iff (w : D.host.E)).1 w.2, neg_mul]
    · funext v
      show (embS D (X.pl v) (D.host.sqrtMinusD * (w : D.host.E))).im =
        (embS D (X.pl v) (w : D.host.E)).re * (embS D (X.pl v) D.host.sqrtMinusD).im
      rw [map_mul, Complex.mul_im, embS_sqrtMinusD_re_eq_zero, embS_coe_F_im_eq_zero]
      ring
end Formalism.L2.SG.Pf.NcReal.JX.CovB
