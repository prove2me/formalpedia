-- Prove2me | solution 1 for GlobalTheory.LeviSectionH.levH_mulVec_x
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:16:41.552787+00:00
-- url     : https://prove2.me/submissions/4b6ae826-aa5a-4862-9e24-2588812ed57d

import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_17.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsPowApply
import Definitions.hex_b3.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalClosed
import Theorems.hex_52.hex_c4.Thm_GlobalTheory_LeviSectionH_vmv_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.LemF.QuotInv
noncomputable section
open GlobalTheory GlobalTheory.LeviSectionH
open Matrix
variable {R : Type} [CommRing R] {n : ℕ}
variable (c : R →+* R) (J : Matrix (Fin n) (Fin n) R)
variable {c J}
variable {x y : Fin n → R}
variable (hxx : x ⬝ᵥ J *ᵥ cv c x = 0) (hyy : y ⬝ᵥ J *ᵥ cv c y = 0) (hxy : x ⬝ᵥ J *ᵥ cv c y = 1)
  (hyx : y ⬝ᵥ J *ᵥ cv c x = 1)
include hxx hyy hxy hyx
namespace GlobalTheory.LeviSectionH
theorem _root_.solution (s r : R) : levH c J x y s r *ᵥ x = s • x := by
  rw [levH, add_mulVec, add_mulVec, one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, vmv_mulVec, vmv_mulVec,
    dotProduct_comm, hxy, dotProduct_comm, hxx]
  module
end GlobalTheory.LeviSectionH
