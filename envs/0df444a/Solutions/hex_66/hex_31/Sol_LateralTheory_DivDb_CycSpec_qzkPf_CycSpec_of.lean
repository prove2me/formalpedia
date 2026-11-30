-- Prove2me | solution 1 for LateralTheory.DivDb.CycSpec_qzkPf.CycSpec_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:57:47.47037+00:00
-- url     : https://prove2.me/submissions/03e913a8-d136-46c1-ada2-46f1b8f4a848

import Definitions.hex_9e.hex_e4.Def_Development_EtaleCohomology_DivisorCycles_CycleCountPf
import Definitions.hex_6e.hex_50.Def_Development_EtaleCohomology_DivisorCycles_CycSpecQzkPf
import Theorems.hex_0c.hex_71.Thm_LateralTheory_DivDb_CycSpec_qzkPf_iter
import Theorems.hex_b2.hex_88.Thm_LateralTheory_DivDb_CycSpec_qzkPf_eig
import Theorems.hex_24.hex_90.Thm_LateralTheory_DivDb_CycSpec_qzkPf_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.CycSpec_qzkPf
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
namespace LateralTheory.DivDb.CycSpec_qzkPf
theorem _root_.solution : LateralTheory.DivDb.CycleCountPf.CycSpec := by
  intro C _ _ _ N n p y π hp hy hyp hd
  classical
  let s := Equiv.Perm.SameCycle.setoid π
  let R : Fin n → Fin n := fun j => (Quotient.mk s j).out
  have hR : ∀ j, π.SameCycle (R j) j := fun j => Quotient.mk_out (s := s) j
  have hR2 : ∀ i j, π.SameCycle i j → R i = R j := fun i j h => by
    show (Quotient.mk s i).out = (Quotient.mk s j).out
    rw [Quotient.sound (s := s) h]
  let k : Fin n → ℕ := fun r => Function.minimalPeriod π r
  have kpos : ∀ r, 0 < k r := fun r => by
    apply Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos π)
    show (⇑π)^[orderOf π] r = r
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl
  have hE : ∀ r, ∃ (β : C) (v : Fin N → C), v ≠ 0 ∧ p r *ᵥ v = v ∧ y ^ k r *ᵥ v = β • v := fun r => by
    refine eig _ _ (hp.1.idem r).eq (hp.2 r) ?_
    rw [iter hyp]
    congr 2
    show (⇑(π ^ k r)) r = r
    rw [Equiv.Perm.coe_pow]; exact Function.iterate_minimalPeriod
  choose β v hv0 hvp hvb using hE
  have β0 : ∀ r, β r ≠ 0 := fun r h0 => by
    obtain ⟨u, hu⟩ := hy.pow (k r)
    apply hv0 r
    have e : ((u⁻¹ : (Mat C N)ˣ) : Mat C N) *ᵥ (y ^ k r *ᵥ v r) = v r := by
      rw [Matrix.mulVec_mulVec, ← hu, Units.inv_mul, Matrix.one_mulVec]
    rw [← e, hvb, h0, zero_smul, Matrix.mulVec_zero]
  have hZ : ∀ r, ∃ z : C, z ^ k r = β r := fun r => IsAlgClosed.exists_pow_nat_eq _ (kpos r)
  choose ζ hζ using hZ
  have hO : ∀ r, ∃ ω : C, IsPrimitiveRoot ω (k r) := fun r => by
    haveI : NeZero ((k r : ℕ) : C) := ⟨Nat.cast_ne_zero.mpr (kpos r).ne'⟩
    exact HasEnoughRootsOfUnity.exists_primitiveRoot C (k r)
  choose ω hω using hO
  have hM : ∀ j, ∃ m, m < k (R j) ∧ (π ^ m) (R j) = j := fun j => by
    obtain ⟨i, -, hi⟩ := (hR j).exists_pow_eq'
    refine ⟨i % k (R j), Nat.mod_lt _ (kpos _), ?_⟩
    rw [Equiv.Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow, hi]
  choose m hmk hm using hM
  let l : Fin n → C := fun j => ζ (R j) * ω (R j) ^ m j
  have hlk : ∀ j, l j ^ k (R j) = β (R j) := fun j => by
    simp only [l, mul_pow, hζ]
    rw [← pow_mul, mul_comm (m j), pow_mul, (hω _).pow_eq_one, one_pow, mul_one]
  have hl0 : ∀ j, l j ≠ 0 := fun j => by
    refine mul_ne_zero ?_ (pow_ne_zero _ ((hω _).ne_zero (kpos _).ne'))
    intro h0; apply β0 (R j); rw [← hζ, h0, zero_pow (kpos _).ne']
  have hW : ∀ j, ∃ w : Fin N → C, w ≠ 0 ∧ y *ᵥ w = l j • w ∧ ∀ q, ¬ π.SameCycle j q → p q *ᵥ w = 0 := fun j => by
    obtain ⟨w, hw0, hwy, hwq⟩ := key hp hyp (R j) (v (R j)) (β (R j)) (l j) (hvp _) (hv0 _) (hvb _) (hlk j) (hl0 j)
    refine ⟨w, hw0, hwy, fun q hq => hwq q fun i hi => hq ?_⟩
    rw [hi]
    exact ((hR j).symm.trans (Equiv.Perm.SameCycle.refl π (R j))).trans
      (Equiv.Perm.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl π (R j)))
  refine ⟨l, ?_, fun j => ⟨?_, hW j⟩⟩
  · intro i j hij
    by_cases hs : π.SameCycle i j
    · have e := hR2 i j hs
      have h1 : ω (R j) ^ m i = ω (R j) ^ m j := by
        have h2 : ζ (R i) * ω (R i) ^ m i = ζ (R j) * ω (R j) ^ m j := hij
        rw [e] at h2
        exact mul_left_cancel₀ (fun h0 => by
          apply β0 (R j); rw [← hζ, h0, zero_pow (kpos _).ne']) h2
      have h3 : m i = m j := (hω (R j)).pow_inj (e ▸ hmk i) (hmk j) h1
      rw [← hm i, ← hm j, h3, e]
    · exfalso
      obtain ⟨wi, hi0, hiy, hiq⟩ := hW i
      obtain ⟨wj, hj0, hjy, hjq⟩ := hW j
      exact hd i j hs (l i) wi wj hi0 hj0 hiy (by rw [hij]; exact hjy) hiq hjq
  · obtain ⟨w, hw0, hwy, -⟩ := hW j
    rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (by rw [Matrix.toLin'_apply]; exact hwy), hw0⟩
end LateralTheory.DivDb.CycSpec_qzkPf
