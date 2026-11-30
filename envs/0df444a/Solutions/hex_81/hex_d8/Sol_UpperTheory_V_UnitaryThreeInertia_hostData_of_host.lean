-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.hostData_of_host
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:56:44.064385+00:00
-- url     : https://prove2.me/submissions/0e6eafd1-eedf-494c-a703-294cd2d117fb

import Definitions.hex_8e.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsHostFrame
import Definitions.hex_c6.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNormalised_a407f4592f87c8cd
import Definitions.hex_29.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CmDatumCharTwoAdicOrderBounds
import Definitions.hex_cc.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_OrdProjNDvd
import Definitions.hex_1e.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostIndex
import Definitions.hex_40.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_HostDataOf
import Theorems.hex_44.hex_40.Thm_UpperTheory_V_HV_Host_mem_X
import Theorems.hex_2b.hex_bd.Thm_UpperTheory_V_HV_cmDatum_char_two_adic_order_bounds
import Theorems.hex_18.hex_3e.Thm_UpperTheory_V_HV_hostIndex
import Theorems.hex_5d.hex_f1.Thm_UpperTheory_V_HV_hostTh1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
namespace UpperTheory.V.UnitaryThreeInertia
theorem _root_.solution :
    ∀ (h : Host) {l : ℕ} [Fact l.Prime] (c : Coef l) (e : ℕ), l ≠ 2 → 1 ≤ e → ∀ ψ ∈ h.X c e, h.R1 l ψ ≤ 2 ^ c2 ψ → HostData l e ψ h.o ∧ XData l ψ h.q := by
  intro h l _ c e hl2 he ψ hψ hR
  have hl : l.Prime := Fact.out
  obtain ⟨hchar, hpar⟩ := (Host.mem_X h).mp hψ
  obtain ⟨-, -, h16, ho, -⟩ := hostIndex h
  have hq : 0 < h.q := Nat.pos_of_neZero h.q
  obtain ⟨-, -, -, -, -, hcond, -, -, -, -, hord⟩ := hostTh1 h _ ψ hchar l hl hl2
  obtain ⟨-, -, -, -, hc⟩ := cmDatum_char_two_adic_order_bounds h _ ψ hchar l hl hl2
  obtain ⟨h12, hTb⟩ := hc hR
  refine ⟨⟨hl2, he, ?_, hpar, ho, ?_, hTb, by omega⟩, hq, hcond, ?_⟩
  · exact even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 16).trans h16)
  · intro r hr hr2
    exact orderOf_dvd_iff_pow_eq_one.mp (hord r hr hr2)
  · have hl3 : 3 ≤ l := by
      have := hl.two_le
      omega
    have hlq : 0 < l * h.q := Nat.mul_pos (by omega) hq
    have hR1 : h.R1 l ψ = 16 * h.o * (l * h.q) ^ 2 * 4 ^ n0 l ψ := rfl
    have hX : l * h.q ≤ (l * h.q) ^ 2 := Nat.le_self_pow two_ne_zero _
    have hoX : 1 * (l * h.q) ^ 2 ≤ h.o * (l * h.q) ^ 2 := Nat.mul_le_mul_right _ ho
    have hmain : 2 * (l * h.q) ≤ 16 * h.o * (l * h.q) ^ 2 := by nlinarith
    calc 2 * (l * h.q) * 4 ^ n0 l ψ ≤ 16 * h.o * (l * h.q) ^ 2 * 4 ^ n0 l ψ := Nat.mul_le_mul_right _ hmain
      _ = h.R1 l ψ := hR1.symm
      _ ≤ 2 ^ c2 ψ := hR
end UpperTheory.V.UnitaryThreeInertia
