-- Prove2me | solution 1 for GlobalTheory.SplitDP.th_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:36:00.806877+00:00
-- url     : https://prove2.me/submissions/60452883-fdb6-4aac-9842-52ca6c6f3c20

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_12.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersOfCompOnGeneratorsStatement
import Definitions.hex_49.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersSplitAugmentationExtension
import Theorems.hex_0c.hex_0e.Thm_GlobalTheory_SplitDP_sub_mem_aug
import Theorems.hex_61.hex_5c.Thm_GlobalTheory_SplitDP_mem_ext_iff
import Theorems.hex_80.hex_44.Thm_GlobalTheory_SplitDP_mk_th
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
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
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitDP
open Finset
variable {B : Type} [CommRing B] {J : Ideal B} {P : Type} [CommRing P] [Algebra B P]
  {𝔞 : Ideal P}
variable {δ : DividedPowers J} {ε : P →ₐ[B] B} {η : DividedPowers 𝔞}
namespace GlobalTheory.SplitDP
theorem _root_.solution (h𝔞 : ∀ p, p ∈ 𝔞 ↔ ε p = 0) (n : ℕ) (x : P) (hx : x ∈ J.map (algebraMap B P) ⊔ 𝔞)
    (y : P) (hy : y ∈ J.map (algebraMap B P) ⊔ 𝔞) :
    th δ ε η n (x + y) = ∑ k ∈ antidiagonal n, th δ ε η k.1 x * th δ ε η k.2 y := by
  have hu := (mem_ext_iff h𝔞 x).1 hx
  have hv := (mem_ext_iff h𝔞 y).1 hy
  have hA : PowerSeries.mk (fun k ↦ algebraMap B P (δ.dpow k (ε (x + y)))) =
      PowerSeries.mk (fun k ↦ algebraMap B P (δ.dpow k (ε x))) *
        PowerSeries.mk (fun k ↦ algebraMap B P (δ.dpow k (ε y))) := by
    ext k
    simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk, map_add]
    rw [δ.dpow_add hu hv, map_sum]
    simp only [map_mul]
  have hE : PowerSeries.mk (fun k ↦ η.dpow k (x + y - algebraMap B P (ε (x + y)))) =
      PowerSeries.mk (fun k ↦ η.dpow k (x - algebraMap B P (ε x))) *
        PowerSeries.mk (fun k ↦ η.dpow k (y - algebraMap B P (ε y))) := by
    ext k
    simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk]
    have e : x + y - algebraMap B P (ε (x + y)) =
        (x - algebraMap B P (ε x)) + (y - algebraMap B P (ε y)) := by
      rw [map_add, map_add]; ring
    rw [e, η.dpow_add (sub_mem_aug h𝔞 x) (sub_mem_aug h𝔞 y)]
  have key : PowerSeries.mk (fun k ↦ th δ ε η k (x + y)) =
      PowerSeries.mk (fun k ↦ th δ ε η k x) * PowerSeries.mk (fun k ↦ th δ ε η k y) := by
    rw [mk_th, mk_th, mk_th, hA, hE]
    ring
  have := congrArg (PowerSeries.coeff n) key
  simpa [PowerSeries.coeff_mul] using this
end GlobalTheory.SplitDP
