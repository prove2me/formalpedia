-- Prove2me | solution 1 for GlobalTheory.AscFin.EndsPf.psi_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:42:58.855306+00:00
-- url     : https://prove2.me/submissions/5c34b5df-92a3-4e68-aa49-58309fce2dea

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentBesselCharacterLaws
import Definitions.hex_bd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsWeilDatumAnisotropicKernelPair
import Definitions.hex_a9.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesPerHaarScale
import Definitions.hex_ce.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardAuxiliaryFramesFitGridEnds
import Theorems.hex_89.hex_f8.Thm_GlobalTheory_AscFin_EndsPf_Chr_psiBes_eq_star_besChar
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.EndsPf
namespace GlobalTheory.AscFin.EndsPf
theorem _root_.solution {D : D7} (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsStdChar D ψ (-1)) {A B S₀ A' Lz : HSp D} {c ρ : ℕ}
    (a : HermitianOrthogonalExtensionData A B c (-1)) (hc : c = 2 * ρ + 1) (d : HypDec B S₀ ρ) (o : OrthDec S₀ A' Lz) (ζ : Fin Lz.rank → D.host.E)
    (hd : IsAuxiliaryVectorWittDec a d) (hz : (d.i₀ * o.iB) *ᵥ ζ = (-D.host.xi0) ^ (ρ + 1) • fun k => a.a k ⟨ρ, by omega⟩) :
    ∀ n ∈ flagN d, psiBes ψ d 1 (vecB o ζ) n = star (besChar ψ (a.besDat (neg_ne_zero.2 one_ne_zero) ρ hc) n) :=
  GlobalTheory.AscFin.EndsPf.Chr.psiBes_eq_star_besChar ψ hψ a hc d o ζ hd hz
end GlobalTheory.AscFin.EndsPf
