-- Prove2me | solution 1 for GlobalTheory.DetInv.PartShift.eig_IP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:44:38.660703+00:00
-- url     : https://prove2.me/submissions/a1e5feca-e6c4-4087-8b45-309f1efe2b3c

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_e5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarAction
import Definitions.hex_ba.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqOfInverse
import Theorems.hex_5e.hex_ff.Thm_GlobalTheory_DetInv_PartShift_mulVec_mulVec_eq_self_of_eigenvector
import Theorems.hex_f4.hex_91.Thm_GlobalTheory_DetInv_PartShift_mem_eig_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv GlobalTheory.DetInv.PartShift
variable {O : Type} [CommRing O] (C : Type) [Field C] [Algebra O C]
  {Γ Λ : Type} [CommRing Γ] [CommRing Λ] {h h' : ℕ}
  {ρ : Γ → Matrix (Fin h) (Fin h) O} {ρ' : Λ → Matrix (Fin h') (Fin h') O}
  {π : Γ →+* Λ} {e : Γ} {P : Matrix (Fin h') (Fin h) O} {I : Matrix (Fin h) (Fin h') O}
namespace GlobalTheory.DetInv.PartShift
theorem _root_.solution (hIP : I * P = ρ e) (he : π e = 1) (σ : Λ →+* O) {v : Fin h → C}
    (hv : v ∈ eig C ρ (σ.comp π)) :
    Matrix.toLin' (I.map (algebraMap O C)) (Matrix.toLin' (P.map (algebraMap O C)) v) = v := by
  rw [mem_eig_iff] at hv
  simp only [Matrix.toLin'_apply]
  exact mulVec_mulVec_eq_self_of_eigenvector hIP he σ v (fun a => hv a)
end GlobalTheory.DetInv.PartShift
