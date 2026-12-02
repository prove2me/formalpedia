-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechPts.compOf_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:28:18.892598+00:00
-- url     : https://prove2.me/submissions/3cc84efc-a79a-45e2-b11d-01b7f70dc289

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_6a.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompOfCechPt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechPts
open CategoryTheory.Limits
variable {Y X : Scheme.{0}} (f : Y ⟶ X)
namespace GlobalTheory.CompanionTheory.CechPts
theorem _root_.solution {k : ℕ} {U V : Scheme.{0}} (g : V ⟶ U) (z : Sx (cech f) k U) (i : Fin (k + 1)) :
    compOf f (Sx.res g z) i = g ≫ compOf f z i :=
  NatTrans.naturality_apply (WidePullback.π (fun _ : Fin (k + 1) => yoneda.map f) i) g.op z
end GlobalTheory.CompanionTheory.CechPts
