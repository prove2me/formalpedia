-- Prove2me | solution 1 for P2M_LateralTheory_E_EmptyVan__EmptyVan_of_bd7429c63000
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:49:18.579641+00:00
-- url     : https://prove2.me/submissions/68654de2-dbc2-4249-a860-6409daa3fee5

import Definitions.hex_8b.hex_d2.Def_Development_EtaleCohomology_EtaleSheaves_CoverPf
import Definitions.hex_4a.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_EmptyVan2
import Theorems.hex_de.hex_28.Thm_P2M_LateralTheory_E_EmptyVan__chains_X_isZero_9c1137d6c3be
import Theorems.hex_d1.hex_68.Thm_P2M_LateralTheory_E_EmptyVan__cc_subsingleton_7388cd8a9efd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.EmptyVan₂
namespace LateralTheory.E.EmptyVan₂
theorem _root_.solution : LateralTheory.E.CoverPf.EmptyVan := by
  intro _ q _ i n S _ hS x
  have : IsEmpty (Spec (CommRingCat.of S)) :=
    ⟨fun p => (p : PrimeSpectrum S).isPrime.ne_top (Subsingleton.elim _ _)⟩
  have := cc_subsingleton (L := res (ZMod q) (tw q i)) (chains_X_isZero (R := ZMod q) (Spec (CommRingCat.of S))) (n + 1)
  exact Subsingleton.elim _ _
end LateralTheory.E.EmptyVan₂
