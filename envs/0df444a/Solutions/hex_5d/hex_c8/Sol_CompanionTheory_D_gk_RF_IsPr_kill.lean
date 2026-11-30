-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.IsPr.kill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:45:39.730471+00:00
-- url     : https://prove2.me/submissions/f89b5e65-3ea2-4155-95ef-bed26255c2e7

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_f2.hex_73.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_RealParabolicDecomposition
import Theorems.hex_00.hex_bd.Thm_CompanionTheory_D_gk_RF_IsPr_dot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
open scoped ComplexOrder
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
open Formalism.MainNotions.S Formalism.REAL
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ} {W : Submodule ℂ (Fin n → ℂ)}
namespace CompanionTheory.D.gk.RF
namespace IsPr
theorem _root_.solution {p : Matrix (Fin n) (Fin n) ℂ} (hp : IsPr W p) {z : Fin n → ℂ} (hz : z ∈ perp J W) :
    p *ᵥ (J *ᵥ z) = 0 := by
  refine dotProduct_star_self_eq_zero.1 ?_
  rw [hp.dot]
  exact hz _ (hp.2.1 _)
end IsPr
end CompanionTheory.D.gk.RF
