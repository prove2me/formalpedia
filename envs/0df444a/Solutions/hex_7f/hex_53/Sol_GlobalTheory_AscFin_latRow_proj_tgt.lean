-- Prove2me | solution 1 for GlobalTheory.AscFin.latRow_proj_tgt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T02:43:52.022993+00:00
-- url     : https://prove2.me/submissions/a7ca5527-97f8-4796-83a9-f3c14236c73b

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_2b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeGridRowStableWittTargetProjections
import Theorems.hex_ac.hex_64.Thm_GlobalTheory_AscFin_ProjTgt_rat_mul_mem_depLat
import Theorems.hex_02.hex_1b.Thm_GlobalTheory_AscFin_ProjTgt_keepX
import Theorems.hex_05.hex_a4.Thm_GlobalTheory_AscFin_ProjTgt_keepY
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
noncomputable section
noncomputable section
namespace GlobalTheory.AscFin
theorem _root_.solution : OnStd fun {D} _ _ {sc} {G} _ F => ∀ σ (_ : 2 * (σ + 1) + 2 ≤ D.R.m)
    (h' : 2 * σ + 2 ≤ D.R.m), ∀ u ∈ latRow G (2 * σ + 2),
      ((F.dB σ h').jX * (F.dB σ h').pX) * u ∈ latRow G (2 * σ + 2) ∧
      ((F.dB σ h').jY * (F.dB σ h').pY) * u ∈ latRow G (2 * σ + 2) := by
  intro D _ T L μ0 _ sc G W M _ F hF σ _ h' u hu
  obtain ⟨h2, he, s, he'⟩ := hF.hB σ h'
  have hL := G.sp.colLat (2 * σ + 2) (by omega) h'
  have hc : σ ≤ 2 * σ + 2 - 1 := by omega
  have kX : ∀ t ∈ G.Λ (.grid (2 * σ + 2) 0),
      ((F.dB σ h').e * (F.dB σ h').qX) *ᵥ t ∈ G.Λ (.grid (2 * σ + 2) 0) := by
    intro t ht
    change t ∈ (vtxOf L G.sp.Vs (2 * σ + 2) 0).lat at ht
    change _ ∈ (vtxOf L G.sp.Vs (2 * σ + 2) 0).lat
    rw [hL] at ht ⊢
    exact GlobalTheory.AscFin.ProjTgt.keepX _ _ hc h2 s he he' _ _ t ht
  have kY : ∀ t ∈ G.Λ (.grid (2 * σ + 2) 0),
      ((F.dB σ h').e' * (F.dB σ h').qY) *ᵥ t ∈ G.Λ (.grid (2 * σ + 2) 0) := by
    intro t ht
    change t ∈ (vtxOf L G.sp.Vs (2 * σ + 2) 0).lat at ht
    change _ ∈ (vtxOf L G.sp.Vs (2 * σ + 2) 0).lat
    rw [hL] at ht ⊢
    exact GlobalTheory.AscFin.ProjTgt.keepY _ _ hc h2 s he he' _ _ t ht
  refine ⟨?_, ?_⟩
  · have e1 : (F.dB σ h').jX * (F.dB σ h').pX = rat ((F.dB σ h').e * (F.dB σ h').qX) := (rat_mul _ _).symm
    rw [e1]
    exact GlobalTheory.AscFin.ProjTgt.rat_mul_mem_depLat (G := G) (.chi (2 * σ + 2) 0) _ kX hu
  · have e1 : (F.dB σ h').jY * (F.dB σ h').pY = rat ((F.dB σ h').e' * (F.dB σ h').qY) := (rat_mul _ _).symm
    rw [e1]
    exact GlobalTheory.AscFin.ProjTgt.rat_mul_mem_depLat (G := G) (.chi (2 * σ + 2) 0) _ kY hu
end GlobalTheory.AscFin
