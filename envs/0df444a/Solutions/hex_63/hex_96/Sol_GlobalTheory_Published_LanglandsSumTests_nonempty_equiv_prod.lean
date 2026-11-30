-- Prove2me | solution 1 for GlobalTheory.Published.LanglandsSumTests.nonempty_equiv_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:17:02.173568+00:00
-- url     : https://prove2.me/submissions/63bf1407-c0be-4298-a067-5db1f402e907

import Mathlib
import Definitions.hex_db.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsSumMultiplicityOne_ba179bc8104ed7c4
import Definitions.hex_ec.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivProdIrrZero
import Definitions.hex_cb.hex_40.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NonemptyEquivParIndZero_c8508f005ecf5534
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_b3.hex_55.Thm_GlobalTheory_LocGL_ProjLine_exists_equiv_prodIrr
import Theorems.hex_22.hex_76.Thm_GlobalTheory_LocGL_detLevi_pts
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_f7.hex_58.Thm_GlobalTheory_SmGL_absPow_add
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_9e.hex_2a.Thm_P2M_GlobalTheory_LocGL_nonempty_prod__equiv_prodIrr_a95ef0962622


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocGL.ProjLine Matrix
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.LanglandsSumTests
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {χ : kˣ →* ℂˣ}
namespace GlobalTheory.Published.LanglandsSumTests
theorem _root_.solution (hχ : IsSmoothChar χ) :
    Nonempty ((parInd pts (ofChar (detLevi pts (χ * absPow k (1 / 2))))).Equiv
      (prod₂ (detRep (Fin 1) χ) (detRep (Fin 1) (χ * absPow k 1)))) := by
  have hν := hχ.mul (isSmoothChar_absPow (k := k) 1)
  obtain ⟨a⟩ := nonempty_prod₂_equiv_prodIrr _ (IrrRep.det (Fin 1) χ hχ).smooth (IrrRep.det (Fin 1) χ hχ).irr
    _ (IrrRep.det (Fin 1) _ hν).smooth (IrrRep.det (Fin 1) _ hν).irr rfl
  obtain ⟨hd, ⟨ψ⟩⟩ := exists_equiv_prodIrr (θ := ![χ, χ * absPow k 1])
    (Fin.forall_fin_two.2 ⟨hχ, hν⟩)
    (x := ![IrrGL.of _ (IrrRep.det (Fin 1) χ hχ).smooth (IrrRep.det (Fin 1) χ hχ).irr,
      IrrGL.of _ (IrrRep.det (Fin 1) _ hν).smooth (IrrRep.det (Fin 1) _ hν).irr])
    (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    (Θ := detLevi pts (χ * absPow k (1 / 2))) fun g => by
      rw [detLevi_pts, Fin.prod_univ_two, mul_assoc χ, mul_assoc χ, ← absPow_add, ← absPow_add]
      norm_num
  exact ⟨Representation.Equiv.trans ψ (Representation.Equiv.symm a)⟩
end GlobalTheory.Published.LanglandsSumTests
