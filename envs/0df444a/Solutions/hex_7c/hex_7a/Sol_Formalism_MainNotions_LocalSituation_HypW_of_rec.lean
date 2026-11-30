-- Prove2me | solution 1 for Formalism.MainNotions.LocalSituation.HypW_of_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:27:14.032201+00:00
-- url     : https://prove2.me/submissions/0702dfa4-91aa-4073-b523-dcb9e6c6207d

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_d0.hex_e7.Def_Formalism_WeaklyAdmissibleFiltrations_StatementTor
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalSituation
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Module TensorProduct
attribute [instance] Sit.grp Sit.topG Sit.fQp Sit.fK₀ Sit.fK Sit.a1 Sit.a2 Sit.a3 Sit.t1
  Sit.rB Sit.rdR Sit.aQB Sit.aKB Sit.tB Sit.aQdR Sit.unramifiedBaseDeRham Sit.aKdR Sit.deRhamFirstCompat Sit.deRhamSecondCompat
  Sit.deRhamThirdCompat Sit.fLL Sit.aLL Sit.topLL Sit.rO Sit.aO Sit.rRA Sit.rRW Sit.aRA Sit.aRW
variable (S : Sit)
variable (E : S.Comparison₂)
namespace Formalism.MainNotions.LocalSituation
theorem _root_.solution {S : Sit} {E : S.Comparison₂} {Y : LocLat S.G S.Qp S.LL S.O} {M0 h0 : ℕ}
    (hc : IsCrysOn S S.W.GKs Y) (hj : ∀ a ∈ Jset S Y, -(M0 : ℤ) ≤ a ∧ a ≤ h0)
    (hN : WClauses S E Y M0 h0 (S.W.N Y)) : HypW S E Y M0 h0 :=
  ⟨hc, hj, _, hN⟩
end Formalism.MainNotions.LocalSituation
