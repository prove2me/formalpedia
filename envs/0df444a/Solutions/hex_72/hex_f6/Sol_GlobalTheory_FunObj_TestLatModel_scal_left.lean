-- Prove2me | solution 1 for GlobalTheory.FunObj.TestLatModel.scal_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:00:19.202503+00:00
-- url     : https://prove2.me/submissions/71f7f0a6-987c-4930-ae72-7cf1ca9fb04f

import Mathlib
import Definitions.hex_c3.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GridTestLatticeLargestSlopeBound
import Definitions.hex_3c.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClPlusAndExistsCoords
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTestLatUnique
import Theorems.hex_4e.hex_4c.Thm_GlobalTheory_FunObj_TestLatModel_finE_rat
import Theorems.hex_00.hex_94.Thm_GlobalTheory_FunObj_TestLatModel_map_rhoVr
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV Formalism.UG Formalism.IndefR
open GlobalTheory.ChiGrid GlobalTheory.TestLat GlobalTheory.CoefModel
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.TestLatModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GlobalTheory.ChiGrid.GridData L sc}
namespace GlobalTheory.FunObj.TestLatModel
theorem _root_.solution {θ : InfFam D} (hθ : IsInfFam θ) (ξ : Module.Dual ℂ (VV ℂ (LaP G))) (Ψ : GLf G → WtSp G)
    (hΨ : ∀ γ g, Ψ (ratIn G γ * g) = rhoW G γ (Ψ g)) (γ : GQ (Xp G)) (γE : UR D.sp.cm (Xp G).gram)
    (h : Bridge.IsRatMat (Xp G) γ γE.1) (x : GA D (Xp G)) : scal θ ξ Ψ (γ.1 * x) = scal θ ξ Ψ x := by
  have e : Ψ (Formalism.IndefR.Lev.finE (Xp G) (γ.1 * x)) = rhoVr (labLL D) (LaP G) γE.1 (Ψ (Formalism.IndefR.Lev.finE (Xp G) x)) := by
    rw [map_mul (Formalism.IndefR.Lev.finE (Xp G)), finE_rat γ γE h, hΨ]
    rfl
  unfold scal
  rw [e, map_rhoVr hθ (Xp G) (LaP G) γ γE.1 h]
end GlobalTheory.FunObj.TestLatModel
