-- Prove2me | solution 1 for GlobalTheory.Published.GreenModel.lab_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:14:20.421661+00:00
-- url     : https://prove2.me/submissions/99ced840-3a3d-420c-97bf-a0b056065dfe

import Mathlib
import Definitions.hex_e6.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterIdempotents_Scalar
import Definitions.hex_a4.hex_47.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemRootsBarXSubC
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_11.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsEigenvalueGLOneEqCuspidalLabelGen_dec3bbb779c6c330

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.GreenModel
open Polynomial Formalism.CyclotomicNorms GlobalTheory.GLq GlobalTheory.GLq.Model CategoryTheory
variable {g : ℕ} [hg : Fact g.Prime]
open Polynomial CategoryTheory
variable {g : ℕ} [hg : Fact g.Prime]
namespace GlobalTheory.Published.GreenModel
namespace _root_.GlobalTheory.Published.GreenModel
theorem _root_.solution {P : (ZMod g)[X]}
    (h : _root_.GlobalTheory.GLq.IsPrimeLab 1 P) : P = X - C (-P.coeff 0) := by
  rw [map_neg, sub_neg_eq_add]
  exact h.1.eq_X_add_C h.2.2.2
end _root_.GlobalTheory.Published.GreenModel
end GlobalTheory.Published.GreenModel
