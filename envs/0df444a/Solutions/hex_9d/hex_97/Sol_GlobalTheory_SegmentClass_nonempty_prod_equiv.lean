-- Prove2me | solution 1 for GlobalTheory.SegmentClass.nonempty_prod_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:03:08.749454+00:00
-- url     : https://prove2.me/submissions/3a045bbb-41cd-4d75-a10e-705765bd1153

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_58.hex_43.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GrothendieckRingPolynomial
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_e8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstAddCommGroupTwo
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_53.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInSupportOfMultiProd
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_b6.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZelevinskySegmentClassExistsForEveryPlacing
import Theorems.hex_21.hex_d3.Thm_GlobalTheory_SegmentClass_cuspRep_cl
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_60.hex_52.Thm_GlobalTheory_SmGL_Placing_parInd_jac_placing
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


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
open scoped TensorProduct
open GlobalTheory GlobalTheory.SegmentClass
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.SegmentClass
theorem _root_.solution (Δ : Segment k) (σ : IrrRep (GL (Fin Δ.d) k)) (hσ : σ.cl = Δ.start)
    (e : (Σ _ : Fin Δ.len, Fin Δ.d) ≃ Fin (Δ.len * Δ.d)) :
    Nonempty ((multiProd e (segTerm σ.ρ Δ.len)).Equiv
      (multiProd (GlobalTheory.Published.consecBlocks Δ.len Δ.d) (segTerm (cuspRep Δ).ρ Δ.len))) := by
  obtain ⟨φ⟩ := IrrRep.cl_eq_iff.1 (hσ.trans (cuspRep_cl Δ).symm)
  obtain ⟨ψ⟩ := (Placing.parInd_jac_placing k (Fin Δ.len) (Fin (Δ.len * Δ.d)) (fun _ => Fin Δ.d) e
    (GlobalTheory.Published.consecBlocks Δ.len Δ.d) _).1 (piTensor (segTerm (cuspRep Δ).ρ Δ.len))
  exact ⟨(GlobalTheory.LocGL.multiProdEquiv e (π := segTerm σ.ρ Δ.len) (σ := segTerm (cuspRep Δ).ρ Δ.len)
    fun a => GlobalTheory.LocGL.twistEquiv φ _).trans ψ⟩
end GlobalTheory.SegmentClass
