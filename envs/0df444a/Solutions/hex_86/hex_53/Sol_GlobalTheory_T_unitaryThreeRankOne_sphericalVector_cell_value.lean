-- Prove2me | solution 1 for GlobalTheory.T.unitaryThreeRankOne_sphericalVector_cell_value
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:21:18.341921+00:00
-- url     : https://prove2.me/submissions/9529efbd-0fb0-453a-bd2b-7d51374e844a

import Mathlib
import Definitions.hex_88.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryThreeRankOneSphericalVectorCellValue
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_b3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryThreeRankOneSphericalVectorCellValueStatement
import Theorems.hex_84.hex_f1.Thm_Formalism_UG_P_fIwasawa_ordL_mul
import Theorems.hex_41.hex_10.Thm_GlobalTheory_BorelUMod_v_eq_exp
import Theorems.hex_cd.hex_64.Thm_GlobalTheory_WeylCell_IsWeylRep_inv
import Theorems.hex_01.hex_f1.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_chiDeltaU_one
import Theorems.hex_e2.hex_f9.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_heisM_apply
import Theorems.hex_fd.hex_80.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_heisM_mul_opp
import Theorems.hex_39.hex_0c.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_heis_inv_val
import Theorems.hex_3f.hex_a7.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_heis_val
import Theorems.hex_6e.hex_ba.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_isBorelU_one
import Theorems.hex_aa.hex_29.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_map_heisM_rev
import Theorems.hex_20.hex_1c.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_mem_KU_of_int
import Theorems.hex_f3.hex_e6.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_monomial_mul_apply
import Theorems.hex_aa.hex_ed.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_ordL_inv
import Theorems.hex_34.hex_04.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_ordL_monomial_entry
import Theorems.hex_ae.hex_8b.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_v_heisM_le
import Theorems.hex_0b.hex_29.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_v_sq_le
import Theorems.hex_ac.hex_f8.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_mem_cellU_last_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open MeasureTheory Matrix
open scoped NNReal TensorProduct
noncomputable section
namespace GlobalTheory.LGrp
open GlobalTheory.PRep
section Unitary
open Formalism.UG
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {α : Type} [LinearOrder α]
omit [Valued L (WithZero (Multiplicative ℤ))]
end Unitary
end GlobalTheory.LGrp
end
end
section
open MeasureTheory Matrix
open scoped NNReal TensorProduct
noncomputable section
namespace GlobalTheory.LGrp
open GlobalTheory.PRep
section Unitary
open Formalism.UG
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {α : Type} [LinearOrder α]
omit [Valued L (WithZero (Multiplicative ℤ))]
end Unitary
end GlobalTheory.LGrp
end
end
section
open MeasureTheory Matrix
open scoped NNReal TensorProduct
noncomputable section
namespace GlobalTheory.LGrp
open GlobalTheory.PRep
section Unitary
open Formalism.UG
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {α : Type} [LinearOrder α]
omit [Valued L (WithZero (Multiplicative ℤ))]
end Unitary
end GlobalTheory.LGrp
end
end
section
open MeasureTheory Matrix
open scoped NNReal TensorProduct
noncomputable section
namespace GlobalTheory.LGrp
open GlobalTheory.PRep
section Unitary
open Formalism.UG
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {α : Type} [LinearOrder α]
omit [Valued L (WithZero (Multiplicative ℤ))]
end Unitary
end GlobalTheory.LGrp
end
end
section
noncomputable section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
namespace GlobalTheory.WeylCell.U21HeisenbergElement
variable {L : Type} [Field L]
theorem heis_mem_GU_iff (σ : L →+* L) {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hr : i.rev = k) (hj : j.rev = j) (p q r : L) :
    Heisenberg₂ hij hjk hik p q r ∈ GU σ n ↔ σ q = -p ∧ σ p = -q ∧ σ r = p * q - r := by
  rw [GlobalTheory.LGrp.mem_GU_iff]
  simp only [heis_inv_val, heis_val, map_heisM_rev σ hr hj]
  constructor
  · intro h
    have h1 := h i j
    have h2 := h j k
    have h3 := h i k
    simp [heisM_apply, hij, hjk, hik, hij.symm, hjk.symm, hik.symm] at h1 h2 h3
    exact ⟨h1.symm, h2.symm, h3.symm⟩
  · rintro ⟨h1, h2, h3⟩ s t
    rw [h1, h2, h3]
end GlobalTheory.WeylCell.U21HeisenbergElement
end
end
section
noncomputable section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
namespace GlobalTheory.WeylCell.U21HeisenbergElement
variable {L : Type} [Field L]
variable [Valued L (WithZero (Multiplicative ℤ))]
theorem value_point : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L)
    (σ : L →+* L) (q : ℕ), IsUnramInv ϖ σ q →
    ∀ (n : ℕ) (k : Fin (n / 2)), ¬ k.val + 1 < n / 2 → ¬ Even n →
    ∀ y : GU σ n, y ∈ KU σ n → IsWeylRep (simpleU k) (y : GL (Fin n) L) →
    ∀ (α : Fin (n / 2) → ℂ) (φ : GU σ n → ℂ), IsSphericalU q α φ → φ 1 = 1 →
    ∀ u : cellU y, φ (y⁻¹ * (u : GU σ n)) = (α k / (q : ℂ) ^ 2) ^ depthU k (u : GU σ n) := by
  intro L _ _ _ ϖ σ q hq n k hk hn y hy hyw α φ hφ hφ1 u0
  obtain ⟨u, hu0⟩ := u0
  obtain ⟨⟨hu1, hu2⟩, hu3⟩ := (mem_cellU_last_iff L ϖ σ q hq n k hk hn y hy hyw u).1 hu0
  obtain ⟨hσσ, hσ, -⟩ := hq
  have hn2 : n = 2 * k.val + 3 := by
    have h2 := Nat.odd_iff.1 (Nat.not_even_iff_odd.1 hn)
    have := k.isLt
    omega
  show φ (y⁻¹ * u) = (α k / (q : ℂ) ^ 2) ^ depthU k u
  unfold depthU cornerU
  have hs : simpleU k = Equiv.swap (lo k) (lo k).rev := by unfold simpleU; rw [if_neg hk]
  set a : Fin n := lo k with ha
  set a' : Fin n := a.rev with ha'
  have hav : a.val = k.val := rfl
  have ha'v : a'.val = k.val + 2 := by rw [ha', Fin.val_rev]; omega
  obtain ⟨m, hmv⟩ : ∃ m : Fin n, m.val = k.val + 1 := ⟨⟨k.val + 1, by omega⟩, rfl⟩
  have haa' : a ≠ a' := fun h => by have := congrArg Fin.val h; omega
  have ham : a ≠ m := fun h => by have := congrArg Fin.val h; omega
  have hma' : m ≠ a' := fun h => by have := congrArg Fin.val h; omega
  have hra : a'.rev = a := by rw [ha', Fin.rev_rev]
  have hrm : m.rev = m := Fin.ext (by rw [Fin.val_rev]; omega)
  set b := ((u : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a m with hb
  set d := ((u : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) m a' with hd
  set c := ((u : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a a' with hc
  have hU : (u : GL (Fin n) L) = Heisenberg₂ ham hma' haa' b d c := by
    refine Units.ext (Matrix.ext fun i j => ?_)
    rw [heis_val, heisM_apply]
    by_cases h1 : a = i ∧ m = j
    · obtain ⟨rfl, rfl⟩ := h1
      simp [ham, ham.symm, hma'.symm, hb]
    by_cases h2 : m = i ∧ a' = j
    · obtain ⟨rfl, rfl⟩ := h2
      simp [ham, hma', hd]
    by_cases h3 : a = i ∧ a' = j
    · obtain ⟨rfl, rfl⟩ := h3
      simp [ham.symm, hma', haa', hc]
    rw [if_neg h1, if_neg h2, if_neg h3, add_zero, add_zero, add_zero]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [if_neg h.ne]
      refine hu3 i j h ?_
      simp only [Fin.lt_iff_val_lt_val, Fin.ext_iff] at h h1 h2 h3 ⊢
      omega
    · rw [if_pos rfl]; exact hu2 i
    · rw [if_neg h.ne']; exact hu1 i j h
  obtain ⟨hσd, hσb, hσc⟩ := (heis_mem_GU_iff σ ham hma' haa' ha'.symm hrm b d c).1 (hU ▸ u.2)
  obtain ⟨hvd, hvb⟩ := v_sq_le hσ hσb hσc
  clear_value b d c
  by_cases hv : Valued.v c ≤ 1
  · have hb1 : Valued.v b ≤ 1 := by
      by_contra h
      push Not at h
      exact absurd (hvb.trans hv) (not_le.2 (one_lt_mul'' h h))
    have huK : u ∈ KU σ n := mem_KU_of_int hσ u fun s t => by
      rw [hU, heis_val]; exact v_heisM_le _ _ _ hb1 (hvd ▸ hb1) hv s t
    have h := hφ 1 1 (y⁻¹ * u) (isBorelU_one σ n) (mul_mem (inv_mem hy) huK)
    rw [one_mul, one_mul] at h
    have h0 : (-ordL c).toNat = 0 := by
      by_cases h0 : c = 0
      · rw [h0]; simp [ordL]
      · rw [GlobalTheory.BorelUMod.v_eq_exp h0, ← WithZero.exp_zero, WithZero.exp_le_exp] at hv
        omega
    rw [h, chiDeltaU_one, hφ1, one_mul, h0, pow_zero]
  push Not at hv
  have hc0 : c ≠ 0 := fun h => by rw [h, map_zero] at hv; exact not_lt_of_ge zero_le' hv
  have he0 : σ c ≠ 0 := (map_ne_zero σ).2 hc0
  have hvc0 : Valued.v c ≠ 0 := (map_ne_zero _).2 hc0
  have hbc : Valued.v b ≤ Valued.v c := by
    rcases le_total (Valued.v b) 1 with h | h
    · exact h.trans hv.le
    · exact (le_mul_of_one_le_left' h).trans hvb
  have hℓ : Heisenberg₂ hma'.symm ham.symm haa'.symm (-b / c) (-d / σ c) (σ c)⁻¹ ∈ GU σ n := by
    rw [heis_mem_GU_iff σ _ _ _ hra hrm]
    refine ⟨?_, ?_, ?_⟩
    · rw [map_div₀, map_neg, hσd, hσσ]; ring
    · rw [map_div₀, map_neg, hσb]; ring
    · rw [map_inv₀, hσσ]
      field_simp
      linear_combination hσc
  let κ : GU σ n := ⟨_, hℓ⟩
  have hκ : κ ∈ KU σ n := mem_KU_of_int hσ κ fun s t => by
    refine v_heisM_le _ _ _ ?_ ?_ ?_ s t
    · rw [map_div₀, Valuation.map_neg]; exact div_le_one_of_le₀ hbc zero_le'
    · rw [map_div₀, Valuation.map_neg, hσ, hvd]; exact div_le_one_of_le₀ hbc zero_le'
    · rw [map_inv₀, hσ]; exact inv_le_one_of_one_le₀ hv.le
  set Pb : GU σ n := y⁻¹ * u * κ with hPb
  have e : Pb * 1 * κ⁻¹ = y⁻¹ * u := by rw [hPb]; group
  have hyK : (y : GL (Fin n) L) ∈ GLint (Fin n) (intL L) := hy.2
  have hyiw := IsWeylRep.inv hyw
  set M : Matrix (Fin n) (Fin n) L := heisM a m a' b d c * heisM a' m a (-b / c) (-d / σ c) (σ c)⁻¹ with hMdef
  have hM := heisM_mul_opp ham hma' haa' b d c (-b / c) (-d / σ c) (σ c)⁻¹
    (by field_simp; linear_combination hσc) (by field_simp; ring) (by field_simp; ring)
  rw [← hMdef] at hM
  have hP : ∀ i j, (((Pb : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j =
      (((y : GL (Fin n) L)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i (Equiv.swap a a' i) *
        M (Equiv.swap a a' i) j := by
    intro i j
    have : (((Pb : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) =
        (((y : GL (Fin n) L)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) * M := by
      rw [hPb, hMdef, ← heis_val ham hma' haa' b d c, ← heis_val hma'.symm ham.symm haa'.symm, ← hU]
      simp [Matrix.mul_assoc, κ]
    rw [this, monomial_mul_apply hyiw, inv_inv, hs]
  have hunit : ∀ i, (((y : GL (Fin n) L)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i (Equiv.swap a a' i) ≠ 0 ∧
      ordL ((((y : GL (Fin n) L)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i (Equiv.swap a a' i)) = 0 :=
    fun i => by
      have := ordL_monomial_entry hyiw (inv_mem hyK) i
      rwa [inv_inv, hs] at this
  clear_value M
  have hB : IsBorelU Pb := by
    intro i j hji
    have hj : j.val < i.val := hji
    rw [hP, hM]
    apply mul_eq_zero_of_right
    have n1 : ∀ s t : Fin n, s.val ≠ t.val → ¬ s = t := fun s t h e => h (congrArg Fin.val e)
    by_cases h1 : i = a
    · rw [h1] at hj
      rw [h1, Equiv.swap_apply_left]
      simp [n1 a' j (by omega), n1 a j (by omega), n1 m j (by omega)]
    by_cases h2 : i = a'
    · rw [h2] at hj
      rw [h2, Equiv.swap_apply_right]
      simp [n1 a' j (by omega), ham.symm, haa'.symm]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    by_cases h3 : i = m
    · rw [h3] at hj
      rw [h3]
      simp [n1 a' j (by omega), n1 m j (by omega), ham, hma'.symm]
    simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, n1 i j (by omega)]
  rw [← e, hφ Pb 1 κ⁻¹ hB (inv_mem hκ), hφ1, mul_one]
  have hdiag : ∀ i : Fin n, i.val < k.val →
      ordL ((((Pb : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i i) = 0 := by
    intro i hi
    have h1 : a ≠ i := fun h => by have := congrArg Fin.val h; omega
    have h2 : a' ≠ i := fun h => by have := congrArg Fin.val h; omega
    have h3 : m ≠ i := fun h => by have := congrArg Fin.val h; omega
    have := (hunit i).2
    rw [hP, hM]
    rw [Equiv.swap_apply_of_ne_of_ne h1.symm h2.symm] at this ⊢
    simpa [h1, h2, h3] using this
  have hdiag_a : ordL ((((Pb : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a a) = -ordL c := by
    obtain ⟨h1, h2⟩ := hunit a
    have h3 : M (Equiv.swap a a' a) a = (σ c)⁻¹ := by
      rw [Equiv.swap_apply_left, hM]
      simp [haa', haa'.symm, ham.symm, hma']
    have h4 : ordL (σ c) = ordL c := by simp only [ordL, hσ]
    rw [hP, h3, P.fIwasawa_ordL_mul _ _ h1 (inv_ne_zero he0), h2, ordL_inv he0, zero_add, h4]
  obtain ⟨D, hD⟩ : ∃ D : ℕ, -ordL c = D := by
    rw [GlobalTheory.BorelUMod.v_eq_exp hc0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hv
    exact Int.eq_ofNat_of_zero_le hv.le
  unfold chiDeltaU
  rw [Finset.prod_eq_single k]
  · rw [dif_pos (by omega)]
    show α k ^ ordL ((((Pb : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a a) *
        (q : ℂ) ^ (-(ordL ((((Pb : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a a)) *
          ((n : ℤ) - 1 - 2 * (k.val : ℤ))) = _
    have e3 : -(D : ℤ) * ((n : ℤ) - 1 - 2 * (k.val : ℤ)) = -((2 * D : ℕ) : ℤ) := by
      rw [show (n : ℤ) - 1 - 2 * (k.val : ℤ) = 2 by omega]; push_cast; ring
    rw [hdiag_a, hD, e3, Int.toNat_natCast, zpow_neg, zpow_natCast, zpow_natCast, div_pow, ← pow_mul, div_eq_mul_inv]
  · intro i _ hik
    have hi : i.val < k.val := by
      have : i.val ≠ k.val := fun h => hik (Fin.ext h)
      omega
    rw [dif_pos (by omega), hdiag _ hi]
    simp
  · simp
end GlobalTheory.WeylCell.U21HeisenbergElement
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
set_option maxHeartbeats 1000000
theorem solution : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L)
    (σ : L →+* L) (q : ℕ), IsUnramInv ϖ σ q →
    ∀ (n : ℕ) (k : Fin (n / 2)), ¬ k.val + 1 < n / 2 → ¬ Even n →
    ∀ y : GU σ n, y ∈ KU σ n → IsWeylRep (simpleU k) (y : GL (Fin n) L) →
    ∀ (α : Fin (n / 2) → ℂ) (φ : GU σ n → ℂ), IsSphericalU q α φ → φ 1 = 1 →
    ∀ u : cellU y, φ (y⁻¹ * (u : GU σ n)) = (α k / (q : ℂ) ^ 2) ^ depthU k (u : GU σ n) := by
  first | exact @GlobalTheory.WeylCell.U21HeisenbergElement.value_point | exact GlobalTheory.WeylCell.U21HeisenbergElement.value_point | (intros; apply GlobalTheory.WeylCell.U21HeisenbergElement.value_point <;> assumption)
