-- Prove2me | solution 1 for HKOT23.BHH.eliminate_one_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T21:58:49.218155+00:00
-- url     : https://prove2.me/submissions/e1338beb-aa5e-49b9-b618-a27386be4596

import Definitions.hex_dd.hex_0f.Def_HKOT23Verified_HKOT23TwoLevelElimination
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_21.hex_31.Thm_HKOT23_BHH_exists_givens_rotation
import Theorems.hex_d6.hex_dc.Thm_HKOT23_BHH_twoLevel_mulVec_pair
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix

namespace HKOT23.BHH



theorem twoLevel_mulVec_off {α : Type*} [Fintype α] [DecidableEq α]
    (e : Bool ↪ α) (W : Matrix α α ℂ)
    (hoff : ∀ x y,x ∉ Set.range e ∨ y ∉ Set.range e → W x y=(1:Matrix α α ℂ) x y)
    (v : α → ℂ) (x : α) (hx : x ∉ Set.range e) : (W*ᵥv) x=v x := by
  have he : W x=(1:Matrix α α ℂ) x := funext (fun y => hoff x y (Or.inl hx))
  change W x ⬝ᵥ v=v x
  rw [he]
  exact congrFun (Matrix.one_mulVec v) x

end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix

namespace HKOT23.BHH





theorem twoPointEmbedding_range {α : Type*} (i j k : α) (hij : i ≠ j) :
    k ∈ Set.range (twoPointEmbedding i j hij) ↔ k=i ∨ k=j := by
  constructor
  · rintro ⟨b,rfl⟩; cases b <;> simp [twoPointEmbedding]
  · rintro (rfl | rfl)
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩

theorem twoLevel_fixes_basis_off {α : Type*} [Fintype α] [DecidableEq α]
    (e : Bool ↪ α) (W : Matrix α α ℂ)
    (hoff : ∀ x y,x ∉ Set.range e ∨ y ∉ Set.range e → W x y=(1:Matrix α α ℂ) x y)
    (k : α) (hk : k ∉ Set.range e) : W*ᵥ(Pi.single k (1:ℂ))=Pi.single k 1 := by
  ext x
  calc
    _ = W x k := by simp
    _ = (1:Matrix α α ℂ) x k := hoff x k (Or.inr hk)
    _ = _ := by simp [Matrix.one_apply,Pi.single_apply,eq_comm]





end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {α : Type*} [Fintype α] [DecidableEq α]
    (K : Subgroup (Matrix.unitaryGroup α ℂ)) (hK : HKOT23.BHH.HasTwoLevelRotations K)
    (i j : α) (hij : i ≠ j) (v : α → ℂ) :
    ∃ W : Matrix.unitaryGroup α ℂ,W ∈ K ∧ (W.val*ᵥv) j=0 ∧
      (∀ w k,k ≠ i → k ≠ j → (W.val*ᵥw) k=w k) ∧
      (∀ k,k ≠ i → k ≠ j → W.val*ᵥ(Pi.single k (1:ℂ))=Pi.single k 1) := by
  classical
  let e := HKOT23.BHH.twoPointEmbedding i j hij
  obtain ⟨U,hU⟩ := HKOT23.BHH.exists_givens_rotation (v i) (v j)
  obtain ⟨W,hW,hpair,hoff⟩ := hK e U
  have hrange (k : α) (hki : k ≠ i) (hkj : k ≠ j) : k ∉ Set.range e := by
    simpa only [e,HKOT23.BHH.twoPointEmbedding_range,not_or] using And.intro hki hkj
  refine ⟨W,hW,?_,?_,?_⟩
  · have hh := HKOT23.BHH.twoLevel_mulVec_pair e U.val W.val hpair hoff v true
    have he : v ∘ e=(fun b => if b then v j else v i) := by funext b; cases b <;> rfl
    rw [he,hU] at hh
    exact hh
  · intro w k hki hkj
    exact HKOT23.BHH.twoLevel_mulVec_off e W.val hoff w k (hrange k hki hkj)
  · intro k hki hkj
    exact HKOT23.BHH.twoLevel_fixes_basis_off e W.val hoff k (hrange k hki hkj)
