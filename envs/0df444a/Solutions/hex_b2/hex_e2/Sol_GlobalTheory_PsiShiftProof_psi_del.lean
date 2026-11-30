-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.psi_del
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:01:21.148358+00:00
-- url     : https://prove2.me/submissions/4714cda5-8fa1-4971-968b-54a9ab2cd07d

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Theorems.hex_d1.hex_7d.Thm_GlobalTheory_PsiShiftProof_psi_comm
import Theorems.hex_88.hex_f5.Thm_GlobalTheory_PsiShiftProof_opp_add
import Theorems.hex_d0.hex_99.Thm_GlobalTheory_PsiShiftProof_opp_nat
import Theorems.hex_4c.hex_02.Thm_GlobalTheory_PsiShiftProof_opp_mul
import Theorems.hex_db.hex_ab.Thm_GlobalTheory_PsiShiftProof_del_phi
import Theorems.hex_2b.hex_ca.Thm_GlobalTheory_PsiShiftProof_phi_opp
import Theorems.hex_54.hex_dd.Thm_GlobalTheory_PsiShiftProof_del_one_add
import Theorems.hex_4e.hex_d0.Thm_GlobalTheory_PsiLemmaCompare_vv_eq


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
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution (t : ℤ_[l]ˣ) (x : k⸨X⸩) : psiPi k l (delPi k t x) = delPi k t (psiPi k l x) := by
  refine psi_comm k l _ (del_phi t) (fun j h0 h1 => ?_) x
  obtain ⟨i, hi, hm⟩ := PadicInt.exists_mem_range ((j : ℤ_[l]) * (t : ℤ_[l]))
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
  obtain ⟨w, hw⟩ := hm
  refine ⟨i, (onePlusPow k l w : k⟦X⟧), Nat.pos_of_ne_zero ?_, hi, ?_⟩
  · rintro rfl
    have h2 : (l : ℤ_[l]) ∣ (j : ℤ_[l]) := by
      rw [← Units.dvd_mul_right (u := t)]; exact ⟨w, by simpa using hw⟩
    have h3 : ‖((j : ℤ) : ℤ_[l])‖ < 1 := by
      rw [PadicInt.norm_lt_one_iff_dvd]; simpa using h2
    rw [PadicInt.norm_int_lt_one_iff_dvd, Int.natCast_dvd_natCast] at h3
    exact absurd (Nat.le_of_dvd h0 h3) (by omega)
  · rw [map_pow, del_one_add, phi_opp, ← map_pow, ← opp_mul, ← opp_mul, eq_add_of_sub_eq' hw, opp_add, opp_nat]
    simp [vv_eq]
end GlobalTheory.PsiShiftProof
