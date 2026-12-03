-- Prove2me | solution 1 for HKOT23.BHH.skipBorrowedControl_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:02:00.111566+00:00
-- url     : https://prove2.me/submissions/00090da4-392b-446a-877f-06d6470e2f50

import Definitions.hex_d1.hex_3f.Def_HKOT23Verified_HKOT23BarencoRegisterCoordinates
import Definitions.hex_e1.hex_76.Def_HKOT23Verified_HKOT23BlockDiagonalNorm
import Definitions.hex_91.hex_e0.Def_HKOT23Verified_HKOT23ControlledRegister
import Definitions.hex_67.hex_19.Def_HKOT23Verified_HKOT23GateGeneratedGroup
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms Thm49Primitives

namespace HKOT23.BHH





theorem barencoRegisterEquiv_symm_inl (n : ℕ) (r : Qubits n) (t : Bool) :
    (barencoRegisterEquiv n).symm (r,Sum.inl t)=Fin.cons t (Fin.cons false r) := rfl

theorem barencoRegisterEquiv_symm_inr (n : ℕ) (r : Qubits n) (t : Bool) :
    (barencoRegisterEquiv n).symm (r,Sum.inr t)=Fin.cons t (Fin.cons true r) := rfl



theorem embedOp_skip_entry {n : ℕ} (p : Fin (n+1))
    (M : Matrix (Qubits n) (Qubits n) ℂ) (x y : Qubits (n+1)) :
    embedOp M (Fin.succAboveEmb p) x y=
      if x p=y p then M (x ∘ p.succAbove) (y ∘ p.succAbove) else 0 := by
  simp [embedOp,Fin.succAboveEmb,Fin.range_succAbove]

theorem skip_second_cons {n : ℕ} (t b : Bool) (r : Qubits n) :
    (Fin.cons t (Fin.cons b r)) ∘ (1:Fin (n+2)).succAbove=Fin.cons t r := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Function.comp_def,Fin.one_succAbove_zero]
  · simp [Function.comp_def,Fin.one_succAbove_succ]











end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms

namespace HKOT23.BHH

















theorem multiControlUnitary_entry (n : ℕ) (U : Matrix.unitaryGroup Bool ℂ)
    (x y : Qubits (n+1)) :
    (multiControlUnitary n U).val x y=
      if Fin.tail x=Fin.tail y then
        (if controlsTrue (Fin.tail x) then U.val (x 0) (y 0) else (1:Matrix Bool Bool ℂ) (x 0) (y 0))
      else 0 := by
  classical
  simp only [multiControlUnitary,Matrix.submatrix_apply,blockDiagonalMatrix,tailHeadEquiv,Equiv.coe_fn_mk]
  split_ifs <;> rfl

end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms Thm49Primitives
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
theorem solution (n : ℕ) (V : Matrix.unitaryGroup Bool ℂ) :
    (HKOT23.BHH.registerEmbeddingHom (Fin.succAboveEmb (1:Fin (n+2))) (HKOT23.BHH.multiControlUnitary n V)).val.submatrix
      (HKOT23.BHH.barencoRegisterEquiv n).symm (HKOT23.BHH.barencoRegisterEquiv n).symm=
      HKOT23.BHH.blockDiagonalMatrix (fun r : Qubits n =>
        if HKOT23.BHH.controlsTrue r then Matrix.fromBlocks V.val 0 0 V.val else (1:Matrix (Bool ⊕ Bool) (Bool ⊕ Bool) ℂ)) := by
  classical
  ext ⟨r,s⟩ ⟨r',s'⟩
  change embedOp (HKOT23.BHH.multiControlUnitary n V).val (Fin.succAboveEmb (1:Fin (n+2)))
      ((HKOT23.BHH.barencoRegisterEquiv n).symm (r,s)) ((HKOT23.BHH.barencoRegisterEquiv n).symm (r',s'))=_
  rw [HKOT23.BHH.embedOp_skip_entry]
  by_cases hr : r=r'
  · subst r'
    cases s <;> cases s' <;> by_cases hf : HKOT23.BHH.controlsTrue r=true <;>
      simp [HKOT23.BHH.barencoRegisterEquiv_symm_inl,HKOT23.BHH.barencoRegisterEquiv_symm_inr,HKOT23.BHH.skip_second_cons,
        HKOT23.BHH.multiControlUnitary_entry,HKOT23.BHH.blockDiagonalMatrix,Matrix.fromBlocks,Matrix.one_apply,hf]
  · cases s <;> cases s' <;>
      simp [HKOT23.BHH.barencoRegisterEquiv_symm_inl,HKOT23.BHH.barencoRegisterEquiv_symm_inr,HKOT23.BHH.skip_second_cons,
        HKOT23.BHH.multiControlUnitary_entry,HKOT23.BHH.blockDiagonalMatrix,Matrix.fromBlocks,Matrix.one_apply,hr]
