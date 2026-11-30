-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.psiK_vv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:44:51.689205+00:00
-- url     : https://prove2.me/submissions/eddf832f-eeba-4292-9050-b35b06c3d514

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_be.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPullBasis
import Theorems.hex_61.hex_22.Thm_GlobalTheory_PsiShiftProof_iota_mem
import Theorems.hex_90.hex_03.Thm_GlobalTheory_PsiShiftProof_mem_of_iota_mem
import Theorems.hex_0f.hex_33.Thm_GlobalTheory_PsiShiftProof_psiK_mem
import Theorems.hex_4e.hex_d0.Thm_GlobalTheory_PsiLemmaCompare_vv_eq
import Theorems.hex_e3.hex_51.Thm_GlobalTheory_PsiLemmaCompare_vv_ne
import Theorems.hex_42.hex_c8.Thm_GlobalTheory_PsiShiftProof_Dp_mul
import Theorems.hex_ee.hex_46.Thm_GlobalTheory_PsiShiftProof_mem_Dp
import Theorems.hex_ce.hex_35.Thm_GlobalTheory_PsiShiftProof_mem_Dp_coeff
import Theorems.hex_a6.hex_22.Thm_GlobalTheory_PsiShiftProof_mem_Dp_zero
import Theorems.hex_0c.hex_c4.Thm_GlobalTheory_PsiShiftProof_one_not_mem
import Theorems.hex_f7.hex_09.Thm_GlobalTheory_PsiShiftProof_psi_coeff_zero
import Theorems.hex_bb.hex_e9.Thm_GlobalTheory_PsiShiftProof_zpow_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiShiftProof
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]
  {R : RingPG k l} {ι : k⸨X⸩ →ₐ[k] k⸨X⸩} (hι : IsCyclotomic R ι)
include hι
variable {ψ : k⸨X⸩ →ₗ[k] k⸨X⸩} (hψ : ∀ x, ι (ψ x) = psiPi k l (ι x))
include hψ
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution : ∃ d : k⟦X⟧, (d : k⸨X⸩) * ψ (vv k) = 1 := by
  have h2 : (2 : ℤ) ≤ l := by exact_mod_cast hl.out.two_le
  have hv : vv k ∈ Dp k 1 := by simpa using zpow_mem (k := k) 1
  obtain ⟨c, hc⟩ := mem_Dp_zero.1 (psiK_mem hι hψ (by omega) hv)
  have hu : IsUnit c := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    intro h0
    obtain ⟨e, he⟩ := PowerSeries.X_dvd_iff.2 h0
    have h3 : ψ (vv k) ∈ Dp k 1 := mem_Dp.2 ⟨e, by rw [hc, he, map_mul, zpow_one, vv_eq]⟩
    have h4 := mem_Dp_coeff.1 (iota_mem hι h3) 0 (by omega)
    have h5 : ι (vv k) ∈ Dp k (l - 1) := by simpa using iota_mem hι hv
    rw [hψ, psi_coeff_zero k l h5, zsmul_eq_mul, mul_eq_zero] at h4
    have h6 := h4.resolve_left (by simp)
    have h7 : ι (vv k) ∈ Dp k l := mem_Dp_coeff.2 fun m hm => by
      rcases eq_or_ne m (l - 1) with rfl | hne
      · exact h6
      · exact mem_Dp_coeff.1 h5 m (by omega)
    have h8 := Dp_mul (mem_of_iota_mem hι (a := 2) (by linarith) h7) (zpow_mem (-1)) (u := 1) (by norm_num)
    rw [zpow_neg_one, mul_inv_cancel₀ vv_ne] at h8
    exact one_not_mem h8
  obtain ⟨d, hd⟩ := hu.exists_left_inv
  exact ⟨d, by rw [hc, ← map_mul, hd, map_one]⟩
end GlobalTheory.PsiShiftProof
