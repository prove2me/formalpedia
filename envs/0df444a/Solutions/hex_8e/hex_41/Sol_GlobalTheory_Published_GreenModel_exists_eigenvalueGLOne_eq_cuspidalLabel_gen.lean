-- Prove2me | solution 1 for GlobalTheory.Published.GreenModel.exists_eigenvalueGLOne_eq_cuspidalLabel_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:38:24.752134+00:00
-- url     : https://prove2.me/submissions/1b5c7c30-301f-4241-a3ec-ee1ca650e2d1

import Mathlib
import Definitions.hex_e6.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterIdempotents_Scalar
import Definitions.hex_a4.hex_47.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemRootsBarXSubC
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_11.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsEigenvalueGLOneEqCuspidalLabelGen_dec3bbb779c6c330
import Theorems.hex_d9.hex_9c.Thm_GlobalTheory_Published_GreenModel_exists_pre
import Theorems.hex_78.hex_cb.Thm_P2M_GlobalTheory_Published_GreenModel_gen_prim__b472fa999d36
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
theorem _root_.solution (L : LabelDatum g) : ∃ y : Gn g 1, ev y = L.gen 1 := by
  obtain ⟨b, hb, h⟩ := exists_pre (gen_prim' L).pow_eq_one
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of fun _ _ => b) (by rw [Matrix.det_fin_one]; exact hb), h⟩
end GlobalTheory.Published.GreenModel
