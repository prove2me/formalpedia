-- Prove2me | solution 1 for GlobalTheory.CoordinateEmbeddingSplits.cEmb_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:41:50.884587+00:00
-- url     : https://prove2.me/submissions/3f23444a-1840-4efc-b993-44cb8aac66b8

import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_10.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousOfMem
import Theorems.hex_fe.hex_23.Thm_GlobalTheory_CoordinateEmbeddingSplits_coord_star
import Theorems.hex_ae.hex_f3.Thm_GlobalTheory_CoordinateEmbeddingSplits_pInf_conj
import Theorems.hex_4d.hex_5a.Thm_GlobalTheory_CoordinateEmbeddingSplits_cEmb_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.CoordinateEmbeddingSplits
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CoordinateEmbeddingSplits
theorem _root_.solution (τ : E →+* ℂ) (x : UA E n) (i j : Fin n) :
    (cEmb τ x⁻¹).val i j = star ((cEmb τ x).val j i) := by
  have h : (x.1.val.map (conjAd E))ᵀ * 1 * x.1.val = 1 := x.2
  rw [Matrix.mul_one] at h
  have h2 : (x.1⁻¹).val = (x.1.val.map (conjAd E))ᵀ := Units.inv_eq_of_mul_eq_one_left h
  rw [cEmb_apply, cEmb_apply, ← coord_star, ← pInf_conj]
  exact congrArg (fun M : Matrix (Fin n) (Fin n) (Ad E) => coord τ (pInf E (M i j))) h2
end GlobalTheory.CoordinateEmbeddingSplits
