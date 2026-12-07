-- Prove2me | solution 2 for GlobalTheory.SlopeRec.facWith_muG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:56:44.130128+00:00
-- url     : https://prove2.me/submissions/98c3b457-c8c8-4862-a52e-bafddeffcfac

import Mathlib
import Definitions.hex_36.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaExponentIdentities
import Definitions.hex_e3.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonnegOfMemCStarSet
import Definitions.hex_8e.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HalfLatticeTypes
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Definitions.hex_da.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FacWithCsNonneg
import Theorems.hex_02.hex_31.Thm_GlobalTheory_SlopeRec_facWith_good
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_c6.hex_8b.Thm_GlobalTheory_SlopeRec_muDef_latCo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SlopeRec
open NumberField Finset Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Indef.Tree GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants Formalism.HN
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt
open Formalism.L2.Pj hiding kap
open GlobalTheory.CompHt hiding rhoB
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (Q : ParamsT D L P) {T : Par D} {j : ℕ} {l : Level T.H}
  {Xo : Moduli (T.Dw j) l} {c : Coeff l} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ D.R.r)
  (dict : ∀ σ, GA D (D.sp.W j) → Σ k, Frame ((U σ).X k).Ψ D.R.r)
variable [StarRing c.F] (h : T.Pins) (hj : InR D j) (CI C2 : ℝ) (Vs : ValFam Xo c) (Hb : Type) [Fintype Hb]
  (NN : Submodule (𝓞 c.F) (cuspW Xo c U (gKap T j)))
  (Ph : cuspW Xo c U (gKapMinus T j) →ₗ[c.F] (Hb → cuspW Xo c U (gKap T j)))
  (e : cuspW Xo c U (gKap T j) →ₗ[c.F] cuspW Xo c U (gKap T j)) (g : ℕ)
local notation "𝐅" => facWith Q U dict h hj CI C2 Vs Hb NN Ph e g
variable {U dict}
namespace GlobalTheory.SlopeRec
theorem _root_.solution (hG : HasGram (nrmAt U dict (gKap T j)))
    (hN : (NN ⊓ (LinearMap.range e).restrictScalars (𝓞 c.F)).FG) :
    (𝐅).muG = slope_sq (nrmAt U dict (gKap T j)) (NN ⊓ (LinearMap.range e).restrictScalars (𝓞 c.F)) := by
  rw [SlopeBoundLiftData.muG, facWith_good Q h hj CI C2 Vs Hb NN Ph e g hG]; exact muDef_latCo hG hN
end GlobalTheory.SlopeRec
