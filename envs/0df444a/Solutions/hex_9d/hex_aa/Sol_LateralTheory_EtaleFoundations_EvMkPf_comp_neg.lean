-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.EvMkPf.comp_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T16:46:59.807304+00:00
-- url     : https://prove2.me/submissions/47c62004-104b-49d5-8656-d7884140a86b

import Definitions.hex_84.hex_95.Def_Development_EtaleCohomology_TateTwists_EtaleSemilinearCohomologyOperationExistsOfEvalua
import Definitions.hex_51.hex_a1.Def_Development_EtaleCohomology_TateTwists_PpEvMkPf
import Theorems.hex_6f.hex_e4.Thm_LateralTheory_EtaleFoundations_EvMkPf_aux

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.EvMkPf
variable {R : Type} [CommRing R] {E : Spc} {I : Cx R}
variable {n : ℤ} (a : ∀ (p : ℕ) (s : ℤ), -(p : ℤ) + n = s → ∀ U : Scheme.{0}, Sx E p U → Sec (I.X s) U)
  (ha : ∀ p s h (V U : Scheme.{0}) (g : V ⟶ U) (x : Sx E p U), Sec.res g (a p s h U x) = a p s h V (x.res g))
namespace LateralTheory.EtaleFoundations.EvMkPf
theorem _root_.solution (k : ℕ) (s : ℤ) (h : -(k : ℤ) + n = s) :
    comp a ha (-(k : ℤ)) s h = (chainsXIso R E k).hom ≫ phi k s (fun U x => a k s h U x) (fun V U g x => ha _ _ _ V U g x) := by
  unfold comp
  rw [dif_pos (by omega)]
  exact aux a ha _ _ (by omega) _ _ _
end LateralTheory.EtaleFoundations.EvMkPf
