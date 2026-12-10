-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ColValS.actAll_mem_TSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T04:47:03.979422+00:00
-- url     : https://prove2.me/submissions/a7d9ec98-0529-4408-aec4-dc64ca9bf6fd

import Definitions.hex_c4.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_CoefficientMapSurjective
import Definitions.hex_88.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColFin
import Definitions.hex_45.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_ActAllCancelInv
import Theorems.hex_43.hex_d6.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_rhoEquiv_symm_coe
import Theorems.hex_54.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_translate_span_eq
import Theorems.hex_99.hex_de.Thm_Formalism_MainNotions_BridgeCSchur_SqRep_inv_apply
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.ColValS
theorem _root_.solution [CharZero K] (lam : ι → DomWeight n) (h : ι → GL (Fin n) K)
    {p : MvPolynomial (ι × Fin n × Fin n) K} (hp : p ∈ Formalism.MainNotions.flipTwoThree.TSpan K lam) :
    Formalism.MainNotions.flipTwoThree.actAll lam (fun τ => ((h τ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) p ∈ Formalism.MainNotions.flipTwoThree.TSpan K lam := by
  rw [Formalism.L2.GlobalTheoryTheory.TraceIntegrality.translate_span_eq] at hp ⊢
  have h1 := Formalism.L2.GlobalTheoryTheory.TraceIntegrality.rhoEquiv_symm_coe lam h⁻¹ ⟨p, hp⟩
  have e : (fun τ => (((h⁻¹ τ : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K)⁻¹) =
      fun τ => ((h τ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    funext τ
    rw [Pi.inv_apply, Matrix.coe_units_inv, Matrix.nonsing_inv_nonsing_inv _ (Matrix.isUnits_det_units (h τ))]
  rw [e] at h1
  rw [← h1]
  exact Submodule.coe_mem _
end Formalism.L2.GlobalTheoryTheory.ColValS
