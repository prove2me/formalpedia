-- Prove2me | solution 1 for Formalism.IndefR.TopMult.isAutFunDef_phiF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:45:09.543191+00:00
-- url     : https://prove2.me/submissions/593691ae-46fe-41c4-ab6d-d2e69dd68d15

import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_64.hex_3e.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedDef
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_TopMult
import Theorems.hex_c9.hex_2e.Thm_Formalism_IndefR_TopMult_adF_comp_mul_one
import Theorems.hex_90.hex_69.Thm_Formalism_IndefR_TopMult_rr_mul_ker
import Theorems.hex_13.hex_dc.Thm_Formalism_IndefR_TopMult_continuous_of_locConst
import Theorems.hex_c2.hex_ef.Thm_Formalism_IndefR_TopMult_fd_span_translates
import Theorems.hex_ce.hex_7f.Thm_Formalism_IndefR_TopMult_phiF_left
import Theorems.hex_b3.hex_39.Thm_Formalism_IndefR_TopMult_phiF_level
import Theorems.hex_e6.hex_25.Thm_Formalism_IndefR_Eqv_ga_facts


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
theorem _root_.solution (hc : c.Is) (hU : OpenLev V J' χ')
    (hF : F ∈ Bridge.AdForms (Bridge.ratF V) c.coef.ρ J' χ') (t : SmT M) : IsAutFunDef V (phiF (pr := pr) F t) := by
  obtain ⟨U, hUo, hUk⟩ := hU
  have hcont : Continuous (phiF (pr := pr) F t) := by
    have := (Eqv.ga_facts D V).1
    refine continuous_of_locConst c.ρ hc.2.2.1 (finHom V).rangeRestrict F (pr.flip t) U hUo ?_
    intro g u hu
    obtain ⟨hk', hχ⟩ := hUk u hu
    exact adF_comp_mul_one hF (finHom V).rangeRestrict g u hk' hχ
  refine ⟨⟨phiF_left hF t, ⟨U, hUo, phiF_level hc hF t U hUk⟩, hcont⟩, ?_⟩
  have hy : ∀ g, ∀ k ∈ GinfC V, F ((finHom V).rangeRestrict (g * k)) = F ((finHom V).rangeRestrict g) := by
    intro g k hk; rw [rr_mul_ker (finHom V) g k hk]
  exact fd_span_translates c.ρ (fun g => F ((finHom V).rangeRestrict g)) (GinfC V) hy (pr.flip t)
end Formalism.IndefR.TopMult
