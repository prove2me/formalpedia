-- Prove2me | solution 1 for Formalism.IndefR.TopMult.adForms_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:48:19.039896+00:00
-- url     : https://prove2.me/submissions/7effbcad-70fb-4283-8755-5d528321220c

import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_64.hex_3e.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedDef
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_TopMult
import Theorems.hex_79.hex_55.Thm_Formalism_IndefR_TopMult_adF_rat
import Theorems.hex_51.hex_e2.Thm_Formalism_IndefR_TopMult_ratF_eq
import Theorems.hex_5a.hex_85.Thm_Formalism_IndefR_TopMult_coef_rho

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.TopMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (θ : Datum.InfFam D) (M : DSModel V S) (c : CoefA V)
  (pr : c.W →ₗ[ℂ] SmT M →ₗ[ℂ] ℂ)
variable {θ M c pr}
variable {J' : Subgroup (Bridge.Gf V)} {χ' : J' →* ℂˣ} {F : Bridge.Gf V → c.W}
namespace Formalism.IndefR.TopMult
theorem _root_.solution (hF : F ∈ Bridge.AdForms (Bridge.ratF V) c.coef.ρ J' χ')
    (γ : GA D V) (hγ : γ ∈ GQ V) (h : Bridge.Gf V) : F ((finHom V).rangeRestrict γ * h) = c.ρ γ (F h) := by
  have e := adF_rat hF ⟨γ, hγ⟩ h
  rwa [ratF_eq, coef_rho] at e
end Formalism.IndefR.TopMult
