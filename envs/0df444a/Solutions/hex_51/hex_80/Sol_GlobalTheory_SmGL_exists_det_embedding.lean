-- Prove2me | solution 1 for GlobalTheory.SmGL.exists_det_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:19:34.244633+00:00
-- url     : https://prove2.me/submissions/bb5695fa-4c12-426a-a866-e0b7050c1862

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_18.hex_14.Thm_GlobalTheory_SmGL_Model_evalOne_bijective
import Theorems.hex_6f.hex_96.Thm_GlobalTheory_SmGL_isSmoothChar_of_isUnram
import Theorems.hex_be.hex_b3.Thm_GlobalTheory_SmGL_isSmooth_ofChar_iff
import Theorems.hex_13.hex_fe.Thm_GlobalTheory_SmGL_isUnram_absPow
import Theorems.hex_85.hex_1f.Thm_GlobalTheory_SmGL_twKer_detRep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult
open GlobalTheory
open GlobalTheory.SmGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type} [Fintype n] [DecidableEq n] {l : ℕ}
namespace GlobalTheory.SmGL
theorem _root_.solution (e : (Σ _ : Fin l, Fin 1) ≃ n) {χ : kˣ →* ℂˣ} (hχ : IsSmoothChar χ) :
    ∃ φ : (detRep n (χ * absPow k (((l : ℂ) - 1) / 2))).IntertwiningMap
      (multiProd e (segTerm (detRep (Fin 1) χ) l)), Function.Injective φ := by
  obtain ⟨ψ⟩ := nonempty_jac_det_equiv e χ
  obtain ⟨φ, hφ⟩ := (Model.evalOne_bijective e ((isSmooth_ofChar_iff _).2
    (hχ.mul (isSmoothChar_of_isUnram (isUnram_absPow k _))).detChar) _).2 ψ.toIntertwiningMap
  refine ⟨φ, (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩
  have h1 : ψ (Submodule.Quotient.mk v) = (φ v).1.1 1 :=
    (congrArg (fun F => F (Submodule.Quotient.mk v)) hφ).symm
  replace h1 : ψ (Submodule.Quotient.mk v) = 0 := h1.trans (congrArg (fun F => F.1.1 1) hv)
  have h2 : v ∈ twKer (detRep n (χ * absPow k (((l : ℂ) - 1) / 2))) (unipRad k e) 1 :=
    (Submodule.Quotient.mk_eq_zero _).1 ((map_eq_zero_iff ψ ψ.injective).1 h1)
  rwa [twKer_detRep] at h2
end GlobalTheory.SmGL
