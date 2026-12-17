-- Prove2me | solution 1 for GlobalTheory.EigWhole.awayAgree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:04:48.495762+00:00
-- url     : https://prove2.me/submissions/0d452808-5b79-47bd-b61c-a9289cb46933

import Mathlib
import Definitions.hex_0e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayAgree
import Definitions.hex_13.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepInlEqInr
import Definitions.hex_ba.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenAwayAgree
import Theorems.hex_db.hex_50.Thm_GlobalTheory_EigWhole_lgOf_inr_eq_inl
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial CategoryTheory AlgebraicGeometry Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.EigWhole
namespace GlobalTheory.EigWhole
theorem _root_.solution : ∀ (D : D7) (O : Setup D), O.Core → ∀ (T : Finset ℕ) (R : ℝ) (c : O.s.Comp),
    GlobalTheory.EigWhole.AwayAgree O T R c :=
  fun _ O _ T R c k z hk v ε y hv => lgOf_inr_eq_inl (O.Φ.C c) (ArIn.ind T) (some R) k z hk v ε y hv
end GlobalTheory.EigWhole
