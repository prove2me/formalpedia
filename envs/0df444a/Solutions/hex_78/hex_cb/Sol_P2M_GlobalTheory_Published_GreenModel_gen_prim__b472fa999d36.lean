-- Prove2me | solution 1 for P2M_GlobalTheory_Published_GreenModel_gen_prim__b472fa999d36
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:40:48.90246+00:00
-- url     : https://prove2.me/submissions/1ab69992-6bc1-49d2-b59b-bb59b4b6630c

import Mathlib
import Definitions.hex_e6.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterIdempotents_Scalar
import Definitions.hex_a4.hex_47.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemRootsBarXSubC
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_11.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsEigenvalueGLOneEqCuspidalLabelGen_dec3bbb779c6c330
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen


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
namespace GlobalTheory.Published.GreenModel
theorem _root_.solution (L : LabelDatum g) : IsPrimitiveRoot (L.gen 1) (g ^ 1 - 1) :=
  L.gen_order 1 one_pos ▸ IsPrimitiveRoot.orderOf _
end GlobalTheory.Published.GreenModel
