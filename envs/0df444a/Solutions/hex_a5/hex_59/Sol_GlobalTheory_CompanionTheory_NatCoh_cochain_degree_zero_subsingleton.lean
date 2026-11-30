-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NatCoh.cochain_degree_zero_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:14:45.635531+00:00
-- url     : https://prove2.me/submissions/f1ac4ea3-9b75-441d-a041-b6141c11dc21

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_71.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainDegreeZeroSubsingleton
import Theorems.hex_4a.hex_a2.Thm_GlobalTheory_CompanionTheory_NatCoh_chain_ext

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
theorem _root_.solution (m m' : Ch 0) : m = m' := by
  refine chain_ext fun i j φ => ?_
  obtain rfl : i = j := Fin.ext (by have := i.2; have := j.2; omega)
  have : φ = 𝟙 _ := Subsingleton.elim _ _
  rw [this, m.map_id, m'.map_id]
  rfl
end GlobalTheory.CompanionTheory.NatCoh
