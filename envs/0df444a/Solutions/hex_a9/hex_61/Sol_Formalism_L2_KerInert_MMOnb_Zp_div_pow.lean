-- Prove2me | solution 1 for Formalism.L2.KerInert.MMOnb.Zp_div_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:21:13.951729+00:00
-- url     : https://prove2.me/submissions/cb3019aa-f76a-4e79-9a45-54302ff0633d

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_8b.hex_0a.Thm_Formalism_ELL_FormalGroupPointsTorsion_two_le
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_33.hex_3e.Thm_Formalism_G_LogP_hb0
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMOnb
variable {D : D7}
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.FrobeniusOrbits
variable (p : ℕ) [hp : Fact p.Prime]
namespace Formalism.L2.KerInert.MMOnb
theorem _root_.solution {q : ℚ} (hq : 0 < q) (h : ∀ j : ℕ, Zp p (q / (p : ℚ) ^ (2 * j))) : False := by
  have hnum : 0 < q.num := Rat.num_pos.2 hq
  set N := q.num.toNat with hN
  have hNZ : (N : ℤ) = q.num := Int.toNat_of_nonneg hnum.le
  have hN1 : 1 ≤ N := by omega
  obtain ⟨a, b, hb, hab⟩ := h N
  have hb0 : (b : ℚ) ≠ 0 := by
    intro h0; apply hb; rw [Nat.cast_eq_zero.1 h0]; exact dvd_zero p
  have hd0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hqN : q = (N : ℚ) / q.den := by
    have : (N : ℚ) = (q.num : ℚ) := by exact_mod_cast hNZ
    rw [this]; exact (Rat.num_div_den q).symm
  have e : ((N : ℤ) * b : ℤ) = a * q.den * (p : ℤ) ^ (2 * N) := by
    have : (N : ℚ) * b = a * q.den * (p : ℚ) ^ (2 * N) := by
      rw [hqN] at hab
      field_simp at hab
      linear_combination hab
    exact_mod_cast this
  have hcop : IsCoprime ((p : ℤ) ^ (2 * N)) (b : ℤ) := by
    have : Nat.Coprime (p ^ (2 * N)) b :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hb)
    have := Nat.isCoprime_iff_coprime.2 this
    push_cast at this
    exact this
  have hdv : (p : ℤ) ^ (2 * N) ∣ (N : ℤ) := hcop.dvd_of_dvd_mul_right ⟨a * q.den, by rw [e]; ring⟩
  have hle : ((p : ℤ) ^ (2 * N)) ≤ (N : ℤ) := Int.le_of_dvd (by omega) hdv
  have hle' : p ^ (2 * N) ≤ N := by exact_mod_cast hle
  have h2 : N < 2 ^ N := Nat.lt_two_pow_self
  have h3 : 2 ^ N ≤ p ^ N := Nat.pow_le_pow_left (by have := hp.out.two_le; omega) N
  have h4 : p ^ N ≤ p ^ (2 * N) := Nat.pow_le_pow_right hp.out.pos (by omega)
  omega
end Formalism.L2.KerInert.MMOnb
