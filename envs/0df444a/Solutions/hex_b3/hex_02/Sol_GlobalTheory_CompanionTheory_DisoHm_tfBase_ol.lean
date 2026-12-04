-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DisoHm.tfBase_ol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:18:58.187436+00:00
-- url     : https://prove2.me/submissions/ab4a50b0-8e71-44f4-8ac5-750bcc9a0410

import Mathlib
import Definitions.hex_c1.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulMPull
import Definitions.hex_aa.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLiftTensorCompatStatement
import Definitions.hex_95.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBiInf
import Theorems.hex_ef.hex_c0.Thm_GlobalTheory_CompanionTheory_DisoHm_dividedPowerFiltration_bot
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Diso GlobalTheory.CompanionTheory.DisoHm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DisoHm
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)}
namespace GlobalTheory.CompanionTheory.DisoHm
theorem _root_.solution (h : OL l O) {s : ℕ} (hs : 1 ≤ s) : TFBase (dividedPowersBot O) l s where
  nil := dividedPowerFiltration_bot _ rfl hs
  tf r x hx := by
    cases r with
    | zero =>
      have h1 : (1 : O) ∈ pdP (dividedPowersBot O) 0 := Ideal.subset_span ⟨[], by simp, by simp, by simp⟩
      simpa using Ideal.mul_mem_left _ x h1
    | succ r =>
      rw [dividedPowerFiltration_bot _ rfl (by omega)] at hx ⊢
      have hl : (l : O) ∈ nonZeroDivisors O := h.tf l (Fact.out : l.Prime).ne_zero
      exact (mul_left_mem_nonZeroDivisors_eq_zero_iff hl).1 hx
  dv n hn := by
    obtain ⟨v, u, hlu, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn l (Fact.out : l.Prime).ne_one
    obtain ⟨w, hw⟩ := (h.unit u hlu).exists_right_inv
    refine ⟨v, w, ?_⟩
    rw [e]
    push_cast
    rw [mul_assoc, hw, mul_one]
end GlobalTheory.CompanionTheory.DisoHm
