-- Prove2me | solution 1 for GlobalTheory.MovedSplitEq.eqAt_latAt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:12:03.082305+00:00
-- url     : https://prove2.me/submissions/519d66c3-c811-4ebd-b0fd-1c11217b7bbb

import Mathlib
import Definitions.hex_f2.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitOff
import Definitions.hex_03.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VertexLatticeEqAtMulSplitSupported
import Theorems.hex_1d.hex_6c.Thm_GlobalTheory_MovedSplitEq_isFrame_colLat
import Theorems.hex_96.hex_50.Thm_GlobalTheory_MovedSplitEq_globLat_both
import Theorems.hex_e7.hex_33.Thm_GlobalTheory_MovedSplitEq_exists_nat_coprime
import Theorems.hex_8a.hex_9d.Thm_GlobalTheory_MovedSplitEq_isFrame_mul
import Theorems.hex_87.hex_0e.Thm_GlobalTheory_MovedSplitEq_finE_supp
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open scoped TensorProduct
open GlobalTheory.MovedDict Formalism.L2.Ker GlobalTheory.SignedHC
open scoped TensorProduct
open GlobalTheory.MovedDict Formalism.L2.Ker GlobalTheory.SignedHC
noncomputable section
open GlobalTheory GlobalTheory.MovedSplitEq
open Matrix
set_option maxHeartbeats 1000000
namespace GlobalTheory.MovedSplitEq
theorem _root_.solution : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : GlobalTheory.ChiGrid.Consts} {G : GlobalTheory.ChiGrid.GridData L sc} {W : G.Weil}
    (S : GridChoice W Set.univ) (X : Node), DefNode D.R.m X → ∀ (q : ℕ), q.Prime → ∀ e : Formalism.L2.Theta.AE D, IsSplitIdem D e →
    GlobalTheory.MovedKappaEx.OffPrime e q → ∀ g y : FinPt G X, SuppAt e (G.V X) g.1 →
    EqAt D q (GlobalTheory.SumSize.latAt S X (g * y)) (GlobalTheory.SumSize.latAt S X y) := by
  intro D T L sc G W S X hX q hq e he hoff g y hs
  obtain ⟨-, -, v, ε, hε, hsum⟩ := he
  have hqv := hoff v ε hε hsum
  obtain ⟨α, rfl, -, hα⟩ := hε
  obtain ⟨p, hpv, hcop⟩ := exists_nat_coprime v hq hqv
  have hβ := isFrame_mul (F := D.host.F) (G.Λ X) _ _ _ (isFrame_colLat (S.N.fr X)) (S.N.u_lat X hX)
  obtain ⟨c, hc⟩ := globLat_both (G.Λ X) _ hβ v p hpv α hα (finG (G.V X) g) (finG (G.V X) y)
    (finE_supp (G.V X) e α hsum g.1 hs) ((S.N.fr X).1.mulVecLin.restrictScalars (𝓞 D.host.E))
  rw [← map_mul] at hc
  exact ⟨p ^ c, Nat.Coprime.pow_left _ hcop, hc⟩
end GlobalTheory.MovedSplitEq
