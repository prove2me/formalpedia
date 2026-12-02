-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Gen.isSimpleRing_of_central_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:40:10.593792+00:00
-- url     : https://prove2.me/submissions/7ade95d1-6b23-477b-ae83-7ce9cf007a0b

import Mathlib
import Definitions.hex_d1.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGDatumOneOneOne
import Definitions.hex_ee.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsReducedTensorIntNumberField
import Definitions.hex_33.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSimpleRingOfCentralIdem
import Theorems.hex_6a.hex_6b.Thm_GlobalTheory_Nrd_reducedNormHom_apply
import Theorems.hex_99.hex_70.Thm_GroundTheory_Brauer_BrauerGroup_baseChange_mk
import Theorems.hex_e6.hex_46.Thm_GroundTheory_Brauer_SkolemNoether_Twist_of_val
import Theorems.hex_f4.hex_b8.Thm_GroundTheory_Brauer_SkolemNoether_Twist_val_of
import Theorems.hex_da.hex_84.Thm_GroundTheory_Brauer_baseChangeTensor_tmul
import Theorems.hex_80.hex_f2.Thm_GroundTheory_Brauer_degree_baseChangeCSA
import Theorems.hex_4f.hex_ed.Thm_GroundTheory_Brauer_degree_matrixCSA
import Theorems.hex_ed.hex_42.Thm_GroundTheory_Brauer_degree_tensorCSA
import Theorems.hex_53.hex_1f.Thm_GroundTheory_Brauer_tensorCSA_carrier
import Theorems.hex_88.hex_e2.Thm_GroundTheory_Brauer_tensorCentralizerAlgEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Nrd.reducedNormHom_apply
attribute [local simp] GroundTheory.Brauer.BrauerGroup.baseChange_mk
attribute [local simp] GroundTheory.Brauer.SkolemNoether.Twist.of_val
attribute [local simp] GroundTheory.Brauer.SkolemNoether.Twist.val_of
attribute [local simp] GroundTheory.Brauer.baseChangeTensor_tmul
attribute [local simp] GroundTheory.Brauer.degree_baseChangeCSA
attribute [local simp] GroundTheory.Brauer.degree_matrixCSA
attribute [local simp] GroundTheory.Brauer.degree_tensorCSA
attribute [local simp] GroundTheory.Brauer.tensorCSA_carrier
attribute [local simp] GroundTheory.Brauer.tensorCentralizerAlgEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open NumberField
open scoped TensorProduct
namespace GlobalTheory.UPel.HT.Gen
theorem _root_.solution {R : Type} [Ring R] [IsSemisimpleRing R] [Nontrivial R]
    (h : ∀ e : R, IsIdempotentElem e → (∀ y, e * y = y * e) → e = 0 ∨ e = 1) : IsSimpleRing R := by
  obtain ⟨n, D, d, _, hd, ⟨φ⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing R
  have hne : ∀ i, (1 : Matrix (Fin (d i)) (Fin (d i)) (D i)) ≠ 0 := fun i => by
    haveI := hd i
    exact one_ne_zero
  obtain _ | _ | n := n
  · exfalso
    obtain ⟨a, b, hab⟩ := exists_pair_ne R
    exact hab (φ.injective (Subsingleton.elim _ _))
  · haveI : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    exact IsSimpleRing.of_ringEquiv (φ.trans (RingEquiv.piUnique _)).symm inferInstance
  · exfalso
    let s : (Π i, Matrix (Fin (d i)) (Fin (d i)) (D i)) := Pi.single 0 1
    have hs : ∀ y, s * y = y * s := fun y => by
      funext i
      by_cases hi : i = 0
      · subst hi; simp [s]
      · simp [s, Pi.single_apply, hi]
    have hidem : IsIdempotentElem (φ.symm s) := by
      rw [IsIdempotentElem, ← map_mul]; congr 1
      funext i; by_cases hi : i = 0
      · subst hi; simp [s]
      · simp [s, Pi.single_apply, hi]
    rcases h (φ.symm s) hidem (fun y => by
        apply φ.injective; rw [map_mul, map_mul, RingEquiv.apply_symm_apply, hs]) with h0 | h1
    · have : s = 0 := by rw [← map_zero φ.symm] at h0; exact φ.symm.injective h0
      exact hne 0 (by simpa [s] using congr_fun this 0)
    · have : s = 1 := by rw [← map_one φ.symm] at h1; exact φ.symm.injective h1
      have h1' := congr_fun this 1
      simp [s, Pi.single_apply] at h1' <;> exact hne 1 h1'.symm
end GlobalTheory.UPel.HT.Gen
