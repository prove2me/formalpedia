-- Prove2me | solution 1 for GlobalTheory.GLm.HcAssoc.blockParabolicProductExtendedByZero_assoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:01:45.379462+00:00
-- url     : https://prove2.me/submissions/36cc1bf2-af93-4a16-9ebf-78ece05255b9

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFielStatement
import Definitions.hex_7f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicProductExtendedByZeroAssoc
import Theorems.hex_b2.hex_02.Thm_GlobalTheory_GLm_HcAssoc_coe_toG
import Theorems.hex_67.hex_0a.Thm_GlobalTheory_GLm_HcAssoc_entN_tl
import Theorems.hex_d6.hex_0d.Thm_GlobalTheory_GLm_HcAssoc_entN_br
import Theorems.hex_41.hex_76.Thm_GlobalTheory_GLm_HcAssoc_par_par
import Theorems.hex_63.hex_33.Thm_GlobalTheory_T_blockParabolic_unitriangular_subgroups_GLnPrimeField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace GlobalTheory.GLm.HcAssoc
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
private lemma tl_tl_of_le {a m n : ℕ} (h : a ≤ m) (M : Mt g n) : tl a (tl m M) = tl a M := by
  ext i j
  have := i.2
  have := j.2
  show entN (tl m M) i j = entN M i j
  exact entN_tl M (by omega) (by omega)
private lemma br_tl_eq_tl_br {a b m k n : ℕ} (h : a + b ≤ m) (hk : b ≤ k) (M : Mt g n) :
    br a b (tl m M) = tl b (br a k M) := by
  ext i j
  have := i.2
  have := j.2
  show entN (tl m M) (a + i) (a + j) = entN (br a k M) i j
  rw [entN_tl (i := a + i) (j := a + j) M (by omega) (by omega),
    entN_br (i := i) (j := j) M (by omega) (by omega)]
private lemma br_add_eq_br_br {a b c n : ℕ} (M : Mt g n) : br (a + b) c M = br b c (br a (b + c) M) := by
  ext i j
  have := i.2
  have := j.2
  show entN M (a + b + i) (a + b + j) = entN (br a (b + c) M) (b + i) (b + j)
  rw [entN_br (i := b + i) (j := b + j) M (by omega) (by omega), Nat.add_assoc, Nat.add_assoc]
end GlobalTheory.GLm.HcAssoc
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.HcAssoc
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLm.HcAssoc
theorem _root_.solution {a b c n : ℕ} (hn : n = a + b + c) (α : Gn g a → ℂ) (β : Gn g b → ℂ) (γ : Gn g c → ℂ)
    (z : Gn g n) :
    ext0 (a + b) c (ext0 a b α β (a + b)) γ n z = ext0 a (b + c) α (ext0 b c β γ (b + c)) n z := by
  obtain ⟨-, -, hu1, -, -, -⟩ := GlobalTheory.T.blockParabolic_unitriangular_subgroups_GLnPrimeField g (a + b) c n hn
  obtain ⟨-, -, hu2, -, -, -⟩ := GlobalTheory.T.blockParabolic_unitriangular_subgroups_GLnPrimeField g a (b + c) n (by omega)
  have hpp := par_par hn (z : Mt g n)
  unfold ext0
  by_cases hA : InPar (a + b) (z : Mt g n) <;> by_cases hB : InPar a (z : Mt g n)
  · rw [coe_toG (hu1 z hA).1, coe_toG (hu2 z hB).2]
    by_cases hX : InPar a (tl (a + b) (z : Mt g n))
    · have hY := (hpp.1 ⟨hA, hX⟩).2
      rw [if_pos hA, if_pos hB, if_pos hX, if_pos hY, tl_tl_of_le (Nat.le_add_right a b),
        br_tl_eq_tl_br (le_refl (a + b)) (Nat.le_add_right b c), br_add_eq_br_br]
      ring
    · have hY : ¬ InPar b (br a (b + c) (z : Mt g n)) := fun hY => hX (hpp.2 ⟨hB, hY⟩).2
      rw [if_pos hA, if_pos hB, if_neg hX, if_neg hY]
      ring
  · have hX : ¬ InPar a (tl (a + b) (z : Mt g n)) := fun hX => hB (hpp.1 ⟨hA, hX⟩).1
    rw [coe_toG (hu1 z hA).1, if_pos hA, if_neg hB, if_neg hX]
    ring
  · have hY : ¬ InPar b (br a (b + c) (z : Mt g n)) := fun hY => hA (hpp.2 ⟨hB, hY⟩).1
    rw [coe_toG (hu2 z hB).2, if_neg hA, if_pos hB, if_neg hY]
    ring
  · rw [if_neg hA, if_neg hB]
end GlobalTheory.GLm.HcAssoc
