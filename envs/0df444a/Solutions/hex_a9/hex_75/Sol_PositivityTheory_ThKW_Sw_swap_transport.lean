-- Prove2me | solution 1 for PositivityTheory.ThKW.Sw.swap_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:29:59.557362+00:00
-- url     : https://prove2.me/submissions/9c8b75b1-2a15-4767-a2bb-c02f1f63fc97

import Mathlib
import Definitions.hex_86.hex_e8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_Imports
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionAutomorphySourceGroup
import Definitions.hex_37.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatH
import Definitions.hex_96.hex_f8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ContinuousDualG
import Theorems.hex_c3.hex_6e.Thm_PositivityTheory_ThKW_Sw_invT_of_inv
import Theorems.hex_67.hex_0b.Thm_PositivityTheory_ThKW_Sw_invT_incl
import Theorems.hex_02.hex_f2.Thm_PositivityTheory_ThKW_Sw_trW_trW
import Theorems.hex_54.hex_40.Thm_PositivityTheory_ThKW_Sw_matHom_dualG
import Theorems.hex_1b.hex_eb.Thm_PositivityTheory_ThKW_Sw_swapOm_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_2d.hex_f6.Thm_GlobalTheory_DualSwap_matHom_dualG
import Theorems.hex_e1.hex_0d.Thm_GlobalTheory_DualSwap_swapOm_apply
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.Sw
open Formalism.IndefR.DatumF GlobalTheory.DualSwap
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E)
variable {nS nT : ℕ} {JS JS' : Matrix (Fin nS) (Fin nS) E} {JT JT' : Matrix (Fin nT) (Fin nT) E}
  (hS : JS'ᵀ * JS = 1) (hT : JT'ᵀ * JT = 1) (ξ₀ : E) (ψ : AddChar (AF F) ℂ)
include hS hT
set_option maxHeartbeats 400000
namespace PositivityTheory.ThKW.Sw
theorem _root_.solution {ξ ξ' : AF F ⊗[F] E} {JA : Matrix (Fin nT) (Fin nT) E} {JB JB' : Matrix (Fin nS) (Fin nS) E}
    (hle : GlobalTheory.WeilM.UG (cA σ) (incM F JB') ≤ GlobalTheory.WeilM.UG (cA σ) (incM F JB)) {κ : Type} [Fintype κ]
    (co : GlobalTheory.WeilM.Darboux (GlobalTheory.WeilM.symp (cA σ) ξ (incM F JA) (incM F JB)) κ)
    (co' : GlobalTheory.WeilM.Darboux (GlobalTheory.WeilM.symp (cA σ) ξ' (incM F JB') (incM F JA)) κ)
    (hco : ∀ x, co'.rho ψ x = co.rho ψ xᵀ)
    {ω : GAF σ JS × GAF σ JT →* Module.End ℂ (WOF F E nS nT → ℂ)}
    {om : GlobalTheory.WeilM.UG (cA σ) (incM F JA) × GlobalTheory.WeilM.UG (cA σ) (incM F JB) →* Module.End ℂ ((κ → AF F) → ℂ)}
    (hom : GlobalTheory.WeilSchrodinger.IsTransportF σ ψ co ω om)
    (om' : GlobalTheory.WeilM.UG (cA σ) (incM F JB') × GlobalTheory.WeilM.UG (cA σ) (incM F JA) →* Module.End ℂ ((κ → AF F) → ℂ))
    (hom' : ∀ a g, om' (a, g) = om (g, Subgroup.inclusion hle a)) :
    GlobalTheory.WeilSchrodinger.IsTransportF σ ψ co' (swapOm σ hS hT ω) om' := by
  intro a b g h hh hg Φ hΦ
  have e1 : mtF σ JT (dualG σ hT g) = b.1.1 :=
    (congrArg Units.val (matHom_dualG σ hT g)).trans (invT_of_inv (matHomF σ JT' g) b hg)
  have e2 : mtF σ JS (dualG σ hS h) = ((Subgroup.inclusion hle a)⁻¹).1.1ᵀ :=
    (congrArg Units.val (matHom_dualG σ hS h)).trans (invT_incl hle (matHomF σ JS' h) a hh)
  have H := hom b (Subgroup.inclusion hle a) (dualG σ hS h) (dualG σ hT g) e1 e2 Φ hΦ
  have th : ∀ (Φ : (κ → AF F) → ℂ), GlobalTheory.WeilSchrodinger.thetaTr F co' ψ Φ =
      trW (m := nS) (n := nT) (GlobalTheory.WeilSchrodinger.thetaTr F co ψ Φ) := fun Φ => funext fun w =>
    congrArg (GlobalTheory.WeilM.thetaSum F) (congrFun (hco w) Φ)
  have e3 : om' (a, b) Φ = om (b, Subgroup.inclusion hle a) Φ := LinearMap.congr_fun (hom' a b) Φ
  refine ⟨e3 ▸ H.1, ?_⟩
  rw [th, th, e3, H.2, swapOm_apply, trW_trW]
end PositivityTheory.ThKW.Sw
