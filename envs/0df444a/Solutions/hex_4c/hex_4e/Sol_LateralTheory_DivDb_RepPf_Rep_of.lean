-- Prove2me | solution 1 for LateralTheory.DivDb.RepPf.Rep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:01:18.300685+00:00
-- url     : https://prove2.me/submissions/c2b6e15f-55e6-401e-86cd-6171fc9723e4

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_a9.hex_02.Def_Development_EtaleCohomology_DivisorCycles_MinCongr
import Theorems.hex_0f.hex_27.Thm_LateralTheory_DivDb_RepPf_E_left
import Theorems.hex_1b.hex_c0.Thm_LateralTheory_DivDb_RepPf_E_right
import Theorems.hex_ee.hex_99.Thm_LateralTheory_DivDb_RepPf_coef_mul
import Theorems.hex_22.hex_06.Thm_LateralTheory_DivDb_RepPf_coef_one
import Theorems.hex_13.hex_58.Thm_LateralTheory_DivDb_RepPf_bb_spec
import Theorems.hex_de.hex_f1.Thm_LateralTheory_DivDb_RepPf_bb_ne
import Theorems.hex_8b.hex_3e.Thm_LateralTheory_DivDb_RepPf_mul_T
import Theorems.hex_ab.hex_6d.Thm_LateralTheory_DivDb_RepPf_intertw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.RepPf
variable {C : Type} [Field C] {N n : ℕ}
namespace LateralTheory.DivDb.RepPf
theorem _root_.solution : Rep := by
  classical
  intro Γ C _ _ N n ρ R p E hp hM hρ
  let f : Γ →* Matrix (Fin n) (Fin n) C :=
    { toFun := fun g => rmat p E (ρ g : Mat C N)
      map_one' := by
        ext i j
        simp only [map_one, Units.val_one]
        exact coef_one hp hM i j
      map_mul' := by
        intro g h
        ext i k
        simp only [map_mul, Units.val_mul]
        rw [Matrix.mul_apply]
        exact coef_mul hp hM (hρ g) (hρ h) i k }
  let r : Γ →* GL (Fin n) C := f.toHomUnits
  have hcol : ∀ k, ∃ v : Fin N → C, p k *ᵥ v = v ∧ v ≠ 0 := by
    intro k
    by_contra hcon
    push_neg at hcon
    apply hp.2 k
    ext x c
    have h1 := hcon (p k *ᵥ Pi.single c 1) (by rw [Matrix.mulVec_mulVec, (hp.1.idem k).eq])
    have h2 := congrFun h1 x
    simpa [Matrix.mulVec_single_one] using h2
  choose v hv using hcol
  let w0 := ∑ k, v k
  have hw : ∀ k, p k *ᵥ w0 = v k := by
    intro k
    simp only [w0, Matrix.mulVec_sum]
    rw [Finset.sum_eq_single k]
    · exact (hv k).1
    · intro m _ hmk
      rw [← (hv m).1, Matrix.mulVec_mulVec, hp.1.ortho (Ne.symm hmk), Matrix.zero_mulVec]
    · simp
  have hu : ∀ k, ∃ u : Fin N → C, u ⬝ᵥ v k = 1 := by
    intro k
    obtain ⟨x, hx⟩ := Function.ne_iff.1 (hv k).2
    have hx' : v k x ≠ 0 := hx
    exact ⟨Pi.single x (v k x)⁻¹, by simp [hx']⟩
  choose u hu using hu
  let A := T E w0
  let B : Matrix (Fin n) (Fin N) C := Matrix.of fun j x => (u (bb E j) ᵥ* E (bb E j) j) x
  refine ⟨r, A, B, ?_, ?_, ?_⟩
  · ext j k
    have hprod : E (bb E j) j * E k (bb E k) = if j = k then p (bb E j) else 0 := by
      split_ifs with h
      · subst h
        rw [(hM.2.2.2.2.1 _ j _ (bb_spec hp hM j).2 (bb_ne hp hM j)).1, hM.2.1]
      · rw [← E_right hp hM (bb E j) j, ← E_left hp hM k (bb E k)]
        calc E (bb E j) j * p j * (p k * E k (bb E k))
            = E (bb E j) j * (p j * p k) * E k (bb E k) := by simp only [mul_assoc]
          _ = 0 := by rw [hp.1.ortho h, mul_zero, zero_mul]
    have hBA : (B * A) j k = (u (bb E j) ᵥ* E (bb E j) j) ⬝ᵥ (E k (bb E k) *ᵥ w0) := rfl
    rw [hBA, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hprod]
    split_ifs with h
    · rw [hw, hu, h, Matrix.one_apply_eq]
    · rw [Matrix.zero_mulVec, dotProduct_zero, Matrix.one_apply_ne h]
  · intro g
    exact intertw hp hM (hρ g) w0
  · intro Z hZ
    have hZE : ∀ j, Z * E j (bb E j) = 0 := by
      intro j
      rw [Matrix.ext_iff_mulVec]
      intro w
      have h1 := hZ (T E w) (fun g => intertw hp hM (hρ g) w)
      ext x
      have h2 := congrFun (congrFun h1 x) j
      rw [mul_T] at h2
      simpa using h2
    have hZp : ∀ j, Z * p j = 0 := by
      intro j
      have h3 : E j (bb E j) * E (bb E j) j = p j := by
        rw [(hM.2.2.2.2.1 j (bb E j) j (bb_ne hp hM j) (bb_spec hp hM j).2).1, hM.2.1 j]
      rw [← h3, ← mul_assoc, hZE j, zero_mul]
    calc Z = Z * ∑ j, p j := by rw [hp.1.complete, mul_one]
      _ = 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun j _ => hZp j
end LateralTheory.DivDb.RepPf
