-- Prove2me | solution 1 for GlobalTheory.SiegQ.cth_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:22:26.963029+00:00
-- url     : https://prove2.me/submissions/08af4ba7-f755-4846-9093-7db67c1ab1e0

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_44.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelLinearOperations
import Definitions.hex_78.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelMulOfPosLevel
import Definitions.hex_20.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUnique
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Theorems.hex_9a.hex_eb.Thm_GlobalTheory_SiegQ_Good_pow
import Theorems.hex_ee.hex_1a.Thm_GlobalTheory_SiegQ_hasProd_ep
import Theorems.hex_fc.hex_44.Thm_GlobalTheory_SiegQ_ep_ne_zero
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold Topology
open GlobalTheory.Sieg GlobalTheory.QFam Filter
namespace GlobalTheory.SiegQ
variable {R : Subring ℂ}
open scoped UpperHalfPlane MatrixGroups Manifold Topology in
open Filter in
variable {R : Subring ℂ} in
private theorem inv_one_sub_inv_eq_neg_mul_inv_one_sub {x : ℂ} (hx : x ≠ 0) : (1 - x⁻¹)⁻¹ = -x * (1 - x)⁻¹ := by
  rw [show (1 : ℂ) - x⁻¹ = (x - 1) / x by field_simp, inv_div, div_eq_mul_inv,
    show x - 1 = -(1 - x) by ring, inv_neg]
  ring
end GlobalTheory.SiegQ
end
end

set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold Topology
open GlobalTheory.Sieg GlobalTheory.QFam Filter
open GlobalTheory GlobalTheory.SiegQ
variable {R : Subring ℂ}
open scoped UpperHalfPlane MatrixGroups Manifold Topology
open Filter
variable {R : Subring ℂ}
namespace GlobalTheory.SiegQ
namespace _root_.GlobalTheory.SiegQ
theorem _root_.solution {c M a : ℕ} (hM : 0 < M) (ha : a < M) {v z : ℂ}
    (hv : ‖v‖ = 1) (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    _root_.GlobalTheory.Sieg.cth c (z ^ M) (z ^ a * v) =
      z ^ _root_.GlobalTheory.SiegQ.expo c M a * _root_.GlobalTheory.SiegQ.unitPart c M a v z := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv
  have hnv1 : ‖v⁻¹‖ ≤ 1 := by rw [norm_inv, hv, inv_one]
  have hnvc : ‖v ^ c‖ ≤ 1 := by rw [norm_pow, hv, one_pow]
  have hnvc' : ‖(v ^ c)⁻¹‖ ≤ 1 := by rw [norm_inv, norm_pow, hv, one_pow, inv_one]
  have hlt : c * a < (c * a / M + 1) * M := by
    have := Nat.lt_div_mul_add (a := c * a) hM
    rw [add_mul, one_mul]
    omega
  have hE : 0 < (c * a / M + 1) * M - c * a := by omega
  have hA := _root_.GlobalTheory.SiegQ.hasProd_ep hM hv.le (by omega : 0 < M + a) hz
  have hB := _root_.GlobalTheory.SiegQ.hasProd_ep hM hnv1 (by omega : 0 < M - a) hz
  have hC := _root_.GlobalTheory.SiegQ.hasProd_ep hM hnvc (by omega : 0 < M + c * a) hz
  have hD := _root_.GlobalTheory.SiegQ.hasProd_ep hM hnvc' hE hz
  have hC0 := _root_.GlobalTheory.SiegQ.ep_ne_zero hM hnvc (by omega : 0 < M + c * a) hz
  have hD0 := _root_.GlobalTheory.SiegQ.ep_ne_zero hM hnvc' hE hz
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ → ℂ, D = fun m => 1 - (z ^ M) ^ (m + 1) * ((z ^ a * v) ^ c)⁻¹ :=
    ⟨_, rfl⟩
  have hDshift : ∀ j, D (j + c * a / M) =
      1 - (v ^ c)⁻¹ * z ^ ((c * a / M + 1) * M - c * a + j * M) := by
    intro j
    rw [hDdef]
    dsimp only
    congr 1
    have h1 : (j + c * a / M + 1) * M = j * M + (c * a / M + 1) * M := by ring
    have hexp : M * (j + c * a / M + 1) = ((c * a / M + 1) * M - c * a + j * M) + c * a := by
      rw [mul_comm, h1]
      omega
    rw [← pow_mul, mul_pow, ← pow_mul, hexp, pow_add, mul_comm a c]
    field_simp
  have hDinv : HasProd (fun m => (D m)⁻¹) ((∏ i ∈ Finset.range (c * a / M), (D i)⁻¹) *
      (_root_.GlobalTheory.SiegQ.ep M (v ^ c)⁻¹ ((c * a / M + 1) * M - c * a) z)⁻¹) := by
    apply HasProd.prod_range_mul
    simp only [hDshift]
    exact hD.inv₀ hD0
  have hfin : ∀ i ∈ Finset.range (c * a / M), (D i)⁻¹ =
      (-v ^ c * (1 - v ^ c * z ^ (c * a - (i + 1) * M))⁻¹) * z ^ (c * a - (i + 1) * M) := by
    intro i hi
    have hi' : (i + 1) * M ≤ c * a := (Nat.le_div_iff_mul_le hM).mp (Finset.mem_range.mp hi)
    have hx : D i = 1 - (v ^ c * z ^ (c * a - (i + 1) * M))⁻¹ := by
      rw [hDdef]
      dsimp only
      congr 1
      have hsplit : z ^ (a * c) = z ^ (M * (i + 1)) * z ^ (c * a - (i + 1) * M) := by
        rw [← pow_add]
        congr 1
        rw [mul_comm a c, mul_comm M (i + 1)]
        omega
      rw [← pow_mul, mul_pow, ← pow_mul, hsplit]
      field_simp
    rw [hx, inv_one_sub_inv_eq_neg_mul_inv_one_sub (mul_ne_zero (pow_ne_zero _ hv0) (pow_ne_zero _ hz0))]
    ring
  have hF : HasProd (fun m => _root_.GlobalTheory.Sieg.cthFac c (z ^ M) (z ^ a * v) (m + 1))
      (_root_.GlobalTheory.SiegQ.ep M v (M + a) z ^ (c ^ 2) *
        _root_.GlobalTheory.SiegQ.ep M v⁻¹ (M - a) z ^ (c ^ 2) *
        (_root_.GlobalTheory.SiegQ.ep M (v ^ c) (M + c * a) z)⁻¹ *
        ((∏ i ∈ Finset.range (c * a / M), (D i)⁻¹) *
          (_root_.GlobalTheory.SiegQ.ep M (v ^ c)⁻¹ ((c * a / M + 1) * M - c * a) z)⁻¹)) := by
    have h := (((hA.pow (c ^ 2)).mul (hB.pow (c ^ 2))).mul (hC.inv₀ hC0)).mul hDinv
    convert h using 1
    funext m
    have e1 : (z ^ M) ^ (m + 1) * (z ^ a * v) = v * z ^ (M + a + m * M) := by
      rw [← pow_mul, show M + a + m * M = M * (m + 1) + a by ring, pow_add]
      ring
    have e2 : (z ^ M) ^ (m + 1) * (z ^ a * v)⁻¹ = v⁻¹ * z ^ (M - a + m * M) := by
      have h1 : M * (m + 1) = m * M + M := by ring
      have h2 : M * (m + 1) = (M - a + m * M) + a := by omega
      rw [← pow_mul, h2, pow_add]
      field_simp
    have e3 : (z ^ M) ^ (m + 1) * (z ^ a * v) ^ c = v ^ c * z ^ (M + c * a + m * M) := by
      rw [← pow_mul, mul_pow, ← pow_mul, show M + c * a + m * M = M * (m + 1) + a * c by ring,
        pow_add]
      ring
    simp only [_root_.GlobalTheory.Sieg.cthFac]
    rw [e1, e2, e3, hDdef]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hu : (-(z ^ a * v)) ^ (((c : ℤ) - (c : ℤ) ^ 2) / 2) =
      z ^ ((a : ℤ) * (((c : ℤ) - (c : ℤ) ^ 2) / 2)) * (-v) ^ (((c : ℤ) - (c : ℤ) ^ 2) / 2) := by
    rw [show -(z ^ a * v) = z ^ a * (-v) by ring, mul_zpow, zpow_mul, zpow_natCast]
  have e4 : (z ^ a * v) ^ c = v ^ c * z ^ (c * a) := by
    rw [mul_pow, ← pow_mul, mul_comm a c]
    ring
  rw [_root_.GlobalTheory.Sieg.cth, hF.tprod_eq, Finset.prod_congr rfl hfin, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hu, e4, _root_.GlobalTheory.SiegQ.expo, _root_.GlobalTheory.SiegQ.unitPart,
    zpow_add₀ hz0, zpow_add₀ hz0, zpow_natCast, zpow_natCast, ← pow_mul]
  simp only [_root_.GlobalTheory.SiegQ.kk, Nat.cast_mul]
  ring
end _root_.GlobalTheory.SiegQ
end GlobalTheory.SiegQ
