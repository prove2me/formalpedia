-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.IsPr.sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:46:10.894212+00:00
-- url     : https://prove2.me/submissions/1d4995b2-23b6-46ed-9146-e535f485c8a3

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_f2.hex_73.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_RealParabolicDecomposition
import Theorems.hex_fe.hex_fd.Thm_CompanionTheory_D_gk_RF_mat_extF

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
theorem _root_.solution {p : Matrix (Fin n) (Fin n) ℂ} (hp : IsPr W p) : p * p = p :=
  mat_extF fun z => by rw [← mulVec_mulVec, hp.2.2 _ (hp.2.1 z)]
end IsPr
end CompanionTheory.D.gk.RF
