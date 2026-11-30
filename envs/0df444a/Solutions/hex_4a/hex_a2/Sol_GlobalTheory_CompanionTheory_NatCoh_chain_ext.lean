-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NatCoh.chain_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:10:51.201157+00:00
-- url     : https://prove2.me/submissions/b8128d58-c89f-425c-8792-a9ea3827f1fc

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_71.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainDegreeZeroSubsingleton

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
namespace GlobalTheory.CompanionTheory.NatCoh
theorem _root_.solution {n : ℕ} {s t : Ch n} (h : ∀ (i j : Fin (n + 1)) (φ : i ⟶ j), val (s.map φ) = val (t.map φ)) : s = t := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j φ => ?_
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact (Multiplicative.toAdd).injective (h i j φ)
end GlobalTheory.CompanionTheory.NatCoh
