-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NatCoh.d_EE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:40:48.440661+00:00
-- url     : https://prove2.me/submissions/a765612c-8676-4104-97b3-9a006895dd3d

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_71.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainDegreeZeroSubsingleton
import Theorems.hex_d4.hex_f7.Thm_GlobalTheory_CompanionTheory_NatCoh_ini_E
import Theorems.hex_0a.hex_93.Thm_GlobalTheory_CompanionTheory_NatCoh_len_E
import Theorems.hex_bd.hex_74.Thm_GlobalTheory_CompanionTheory_NatCoh_d_eq
import Theorems.hex_47.hex_bc.Thm_GlobalTheory_CompanionTheory_NatCoh_dp_EE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' v u v' u' v'' u''
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NatCoh
variable {R : Type} [CommRing R] (N : Mn ⥤ ModuleCat.{w} R)
namespace GlobalTheory.CompanionTheory.NatCoh
theorem _root_.solution {p : ℕ} (f : Ch (p + 1) → Vv N) (a b : ℕ) (m : Ch p) :
    (d N (p + 1) (f : Cn N (p + 1)) (E b (E a m)) : Vv N) =
      dp N (fun x => f (E b x)) (E a m) + (-1 : ℤ) ^ (p + 1) • f (E (a + b) m) +
        (-1 : ℤ) ^ (p + 2) • gp N b (f (E a m)) := by
  have h' := d_eq N f (E b (E a m))
  rwa [len_E, ini_E, dp_EE] at h'
end GlobalTheory.CompanionTheory.NatCoh
