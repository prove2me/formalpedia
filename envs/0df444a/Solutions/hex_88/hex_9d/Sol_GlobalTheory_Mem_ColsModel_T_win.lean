-- Prove2me | solution 1 for GlobalTheory.Mem.ColsModel.T_win
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:21:14.890596+00:00
-- url     : https://prove2.me/submissions/c13077a2-8dfc-47f7-a6ce-a1a6dceca7aa

import Mathlib
import Definitions.hex_c6.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_89.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemberFormsNonempty
import Definitions.hex_31.hex_9c.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_MuCardLeTwo
import Definitions.hex_4a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralDetOfPreservesLattice
import Definitions.hex_77.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsPotential
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ColsModel
open Formalism.BasicNotions NumberField IsDedekindDomain
open GlobalTheory.MemberTorsor
variable (B : Pre)
namespace GlobalTheory.Mem.ColsModel
theorem _root_.solution (C : Cols0 B) (u : B.Word) : (C.mem u).A.Tstar ≤ ((C.mem u).A.T : ℝ) ∧
    ((C.mem u).A.T : ℝ) ≤ (1 + 1 / ((B.R.f : ℝ) * B.R.k)) * (C.mem u).A.Tstar := by
  unfold ColumnsAtT.Tstar ColumnsAtT.Xu
  rw [C.A_T, C.A_duStar, C.A_Dstar, C.A_GamP]
  exact B.T_win u
end GlobalTheory.Mem.ColsModel
