-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.DetG.detFac_gMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:34:56.204065+00:00
-- url     : https://prove2.me/submissions/5fcbb620-4b47-4995-be37-db8ddfe6f121

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_25.hex_47.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetFacGMatEqOne
import Theorems.hex_db.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_DetG_det_genU
import Theorems.hex_bc.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_DetG_wBlock_gMat
import Theorems.hex_db.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_DetG_omBlock_gMat
import Theorems.hex_e9.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_PB_minorIJ_omIdx
import Theorems.hex_74.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_minorIJ_wIdx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.DetG
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
variable (Ψ : Type) (p q : ℕ) (Ω : Type) [Field Ω] (τ : Ψ)
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.DetG
theorem _root_.solution (Ψ : Type) (p q : ℕ) (Ω : Type) [Field Ω] (τ : Ψ) (i : Fin (p + q)) :
    detFac p i (gMat p q Ω τ) = 1 := by
  have hw : minorIJ (gMat p q Ω τ) (wIdx (p + q) p) (wIdx (p + q) p) = 1 := by
    rw [minorIJ_wIdx, wBlock_gMat]
    exact det_genU Ω (rk Ψ p q) (.inl τ)
  have ho : minorIJ (gMat p q Ω τ) (omIdx (p + q) p) (omIdx (p + q) p) = 1 := by
    rw [minorIJ_omIdx, omBlock_gMat]
    exact det_genU Ω (rk Ψ p q) (.inr τ)
  simp only [detFac, hw, ho, ite_self, mul_one]
end GlobalTheory.CompanionTheory.Ar.PB.FMX.DetG
