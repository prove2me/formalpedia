-- Prove2me | solution 1 for GlobalTheory.HilbertNinety.hilbert90_matrix_subalgebra_norm_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:03:09.263135+00:00
-- url     : https://prove2.me/submissions/7c2ed439-ef61-45f9-8422-b90ac1f84eaf

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_03.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLinearEquivOfPiFinPowFiniteStatement
import Definitions.hex_6a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisDescentSemilinearBijectiveStatement
import Definitions.hex_df.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoboundaryOfNormOneInSubalgebra
import Theorems.hex_39.hex_ed.Thm_GlobalTheory_HilbertNinety_coe_galAct
import Theorems.hex_41.hex_e4.Thm_GlobalTheory_HilbertNinety_tw_semilin
import Theorems.hex_e9.hex_e1.Thm_GlobalTheory_HilbertNinety_nrmG_one
import Theorems.hex_40.hex_3d.Thm_GlobalTheory_HilbertNinety_tw_pow_finrank
import Theorems.hex_28.hex_fe.Thm_GlobalTheory_HilbertNinety_sumMap_mem
import Theorems.hex_04.hex_d0.Thm_GlobalTheory_HilbertNinety_sumMap_transfer
import Theorems.hex_20.hex_ba.Thm_GlobalTheory_T_galoisDescent_sum_basis_smul_ker_bijective
import Theorems.hex_42.hex_7b.Thm_GlobalTheory_T_nonempty_linearEquiv_of_pi_fin_pow_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.HilbertNinety
variable {F F' : Type} [Field F] [Field F'] [Algebra F F']
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.HilbertNinety
theorem _root_.solution : ∀ (F F' : Type) [Field F] [Field F'] [Algebra F F'] [Finite F'] (s : F' ≃ₐ[F] F'),
    (∀ t : F' ≃ₐ[F] F', t ∈ Subgroup.zpowers s) → ∀ (n : ℕ) (B : Subalgebra F' (Matrix (Fin n) (Fin n) F')),
    (∀ x ∈ B, x.map s ∈ B) → ∀ ε : GL (Fin n) F', (ε : Matrix (Fin n) (Fin n) F') ∈ B → nrm s ε = 1 →
    ∃ x : GL (Fin n) F', (x : Matrix (Fin n) (Fin n) F') ∈ B ∧ ε = x⁻¹ * galAct F F' n s x := by
  intro F F' _ _ _ _ s hs n B hB ε hεB hnrm
  haveI hMf : Finite (Matrix (Fin n) (Fin n) F') := inferInstanceAs (Finite (Fin n → Fin n → F'))
  haveI : Finite (GL (Fin n) F') := Finite.of_injective (fun u : GL (Fin n) F' => (u : Matrix (Fin n) (Fin n) F'))
    (fun u v h => Units.ext h)
  have hinv : ((ε⁻¹ : GL (Fin n) F') : Matrix (Fin n) (Fin n) F') ∈ B := by
    have hpos := (isOfFinOrder_of_finite ε).orderOf_pos
    have he : ε⁻¹ = ε ^ (orderOf ε - 1) := by
      refine (eq_inv_of_mul_eq_one_left ?_).symm
      rw [← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
    rw [he, Units.val_pow_eq_pow_val]
    exact pow_mem hεB _
  have h1 : (((1 : GL (Fin n) F')⁻¹ : GL (Fin n) F') : Matrix (Fin n) (Fin n) F') ∈ B := by
    simpa using B.one_mem
  set l := Module.finrank F F'
  have hl : 0 < l := Module.finrank_pos
  let b := Module.finBasis F F'
  have hT := GlobalTheory.T.galoisDescent_sum_basis_smul_ker_bijective F F' s hs B (tw s B hB ε hinv) (tw_semilin s B hB ε hinv)
    (tw_pow_finrank s B hB ε hinv hnrm) (Fin l) b
  have hT0 := GlobalTheory.T.galoisDescent_sum_basis_smul_ker_bijective F F' s hs B (tw s B hB 1 h1) (tw_semilin s B hB 1 h1)
    (tw_pow_finrank s B hB 1 h1 (nrmG_one s _)) (Fin l) b
  obtain ⟨injM, surjM⟩ := sumMap_transfer s B hB ε hinv b hT
  obtain ⟨injN, surjN⟩ := sumMap_transfer s B hB 1 h1 b hT0
  have hrange : LinearMap.range (sumMap s B (keyP s B ε) b) = LinearMap.range (sumMap s B (keyP s B 1) b) := by
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨w, hw⟩ := surjN _ (sumMap_mem s B ε b v)
      exact ⟨w, hw⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨w, hw⟩ := surjM _ (sumMap_mem s B 1 b v)
      exact ⟨w, hw⟩
  let e : (Fin l → keyP s B ε) ≃ₗ[fix s B] (Fin l → keyP s B 1) :=
    ((LinearEquiv.ofInjective _ injM).trans (LinearEquiv.ofEq _ _ hrange)).trans
      (LinearEquiv.ofInjective _ injN).symm
  obtain ⟨ψ⟩ := GlobalTheory.T.nonempty_linearEquiv_of_pi_fin_pow_finite (fix s B) (keyP s B ε) (keyP s B 1) l hl ⟨e⟩
  have h1N : (1 : Matrix (Fin n) (Fin n) F') ∈ keyP s B 1 :=
    ⟨B.one_mem, by simp [Matrix.map_one _ (map_zero s) (map_one s)]⟩
  set x : Matrix (Fin n) (Fin n) F' := ((ψ.symm ⟨1, h1N⟩ : keyP s B ε) : Matrix (Fin n) (Fin n) F') with hxdef
  have hxM : x ∈ keyP s B ε := (ψ.symm ⟨1, h1N⟩).2
  have hgen : ∀ m : keyP s B ε, ∃ r : fix s B, (m : Matrix (Fin n) (Fin n) F') = (r : Matrix (Fin n) (Fin n) F') * x := by
    intro m
    have hmem : ((ψ m : keyP s B 1) : Matrix (Fin n) (Fin n) F') ∈ fix s B := by
      refine ⟨(ψ m).2.1, ?_⟩
      have := (ψ m).2.2
      simpa using this
    let r0 : fix s B := ⟨_, hmem⟩
    refine ⟨r0, ?_⟩
    have hr : (ψ m : keyP s B 1) = r0 • (⟨1, h1N⟩ : keyP s B 1) := by
      apply Subtype.ext
      simp [Subring.smul_def, r0]
    have := congrArg (fun z => ((ψ.symm z : keyP s B ε) : Matrix (Fin n) (Fin n) F')) hr
    simp only [LinearEquiv.symm_apply_apply, map_smul, Submodule.coe_smul, Subring.smul_def, smul_eq_mul] at this
    exact this
  obtain ⟨v, hv⟩ := surjM 1 B.one_mem
  choose r hr using fun i => hgen (v i)
  set c : Matrix (Fin n) (Fin n) F' := ∑ i, b i • (r i : Matrix (Fin n) (Fin n) F')
  have hcx : c * x = 1 := by
    rw [← hv]
    simp only [c, sumMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, smul_mul_assoc, hr]
  have hxc : x * c = 1 := mul_eq_one_comm.1 hcx
  let X : GL (Fin n) F' := ⟨x, c, hxc, hcx⟩
  have hX : (X : Matrix (Fin n) (Fin n) F') = x := rfl
  refine ⟨X, hX ▸ hxM.1, ?_⟩
  have hsX : galAct F F' n s X = X * ε := by
    apply Units.ext
    rw [coe_galAct, Units.val_mul, hX]
    calc x.map s = x.map s * ((ε⁻¹ : GL (Fin n) F') : Matrix (Fin n) (Fin n) F') * (ε : Matrix (Fin n) (Fin n) F') := by
          rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
      _ = x * ε := by rw [hxM.2]
  rw [hsX, inv_mul_cancel_left]
end GlobalTheory.HilbertNinety
