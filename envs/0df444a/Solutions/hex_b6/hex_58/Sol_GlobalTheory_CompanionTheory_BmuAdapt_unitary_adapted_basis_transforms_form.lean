-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BmuAdapt.unitary_adapted_basis_transforms_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:05:50.782598+00:00
-- url     : https://prove2.me/submissions/d0571c39-193b-466a-9996-04f102cd0b69

import Mathlib
import Definitions.hex_1e.hex_e7.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGap
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_95.hex_20.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_IwaCore
import Definitions.hex_6e.hex_85.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_AdaptExists
import Theorems.hex_39.hex_25.Thm_GlobalTheory_CompanionTheory_BmuAdapt_herm_add_left
import Theorems.hex_b0.hex_d6.Thm_GlobalTheory_CompanionTheory_BmuAdapt_herm_sub_left
import Theorems.hex_74.hex_13.Thm_GlobalTheory_CompanionTheory_BmuAdapt_herm_smul_left
import Theorems.hex_11.hex_2b.Thm_GlobalTheory_CompanionTheory_BmuAdapt_herm_add_right
import Theorems.hex_4e.hex_80.Thm_GlobalTheory_CompanionTheory_BmuAdapt_herm_sub_right
import Theorems.hex_2e.hex_25.Thm_GlobalTheory_CompanionTheory_BmuAdapt_herm_smul_right
import Theorems.hex_8a.hex_ae.Thm_GlobalTheory_CompanionTheory_BmuAdapt_star_inv_sqrt_two_bis
import Theorems.hex_63.hex_46.Thm_GlobalTheory_CompanionTheory_BmuAdapt_inv_sqrt_two_mul_self_bis
import Theorems.hex_59.hex_1e.Thm_GlobalTheory_CompanionTheory_BmuAdapt_herm_bvec
import Theorems.hex_fa.hex_94.Thm_GlobalTheory_CompanionTheory_BmuAdapt_unitary_adapted_basis_entry
import Theorems.hex_25.hex_cb.Thm_GlobalTheory_CompanionTheory_BmuAdapt_A_pp
import Theorems.hex_e9.hex_f7.Thm_GlobalTheory_CompanionTheory_BmuAdapt_A_qq
import Theorems.hex_c9.hex_4f.Thm_GlobalTheory_CompanionTheory_BmuAdapt_A_zp
import Theorems.hex_ad.hex_73.Thm_GlobalTheory_CompanionTheory_BmuAdapt_A_pz
import Theorems.hex_e7.hex_2b.Thm_GlobalTheory_CompanionTheory_BmuAdapt_A_zq
import Theorems.hex_1d.hex_19.Thm_GlobalTheory_CompanionTheory_BmuAdapt_A_qz
import Theorems.hex_78.hex_c1.Thm_GlobalTheory_CompanionTheory_BmuAdapt_Q_pq
import Theorems.hex_bb.hex_e3.Thm_GlobalTheory_CompanionTheory_BmuAdapt_Q_qp
import Theorems.hex_e2.hex_d9.Thm_GlobalTheory_CompanionTheory_BmuAdapt_Q_pz
import Theorems.hex_c0.hex_e4.Thm_GlobalTheory_CompanionTheory_BmuAdapt_Q_qz
import Theorems.hex_c4.hex_88.Thm_GlobalTheory_CompanionTheory_BmuAdapt_Q_zp
import Theorems.hex_4f.hex_64.Thm_GlobalTheory_CompanionTheory_BmuAdapt_Q_zq
import Theorems.hex_52.hex_2d.Thm_GlobalTheory_CompanionTheory_BmuAdapt_Q_eq_A
import Theorems.hex_80.hex_79.Thm_GlobalTheory_CompanionTheory_BmuAdapt_col_p
import Theorems.hex_96.hex_d2.Thm_GlobalTheory_CompanionTheory_BmuAdapt_col_q
import Theorems.hex_16.hex_be.Thm_GlobalTheory_CompanionTheory_BmuAdapt_col_o

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants CompanionTheory.D.Upq.Sm CompanionTheory.Bmu
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BmuAdapt
namespace GlobalTheory.CompanionTheory.BmuAdapt
theorem _root_.solution (k r : ℕ) (hk : 1 ≤ k) : (G0 k r)ᴴ * Hpk k r * G0 k r = Hq k r := by
  ext i j
  rw [unitary_adapted_basis_entry]
  have hs := inv_sqrt_two_mul_self_bis
  have hP : (wI k r 0).val = r := by simp [wI]
  have hQ : (wI k r (Fin.last k)).val = r + k := by simp [wI]
  have hPQ : (wI k r 0).val ≠ r + k := by omega
  have hQP : (wI k r (Fin.last k)).val ≠ r := by omega
  have e1 := A_pp hk hP hP
  have e2 := A_qq hk hQ hQ
  have e3 := A_pz hk hP hQP
  have e4 := A_zp hk hQP hP
  by_cases hjp : j.val = r
  · rw [col_p hjp]
    by_cases hip : i.val = r
    · rw [col_p hip]
      have q : Hq k r i j = 0 := Q_pz hip (by omega)
      simp only [herm_smul_left, herm_smul_right, herm_add_left, herm_add_right, herm_bvec, star_inv_sqrt_two_bis, e1, e2, e3, e4, q]
      ring
    · by_cases hiq : i.val = r + k
      · rw [col_q hk hiq]
        have q : Hq k r i j = 1 := Q_qp hiq hjp
        simp only [herm_smul_left, herm_smul_right, herm_add_left, herm_sub_right, herm_add_right, herm_bvec, star_inv_sqrt_two_bis, e1, e2, e3, e4, q]
        linear_combination 2 * hs
      · rw [col_o hip hiq]
        have q : Hq k r i j = 0 := Q_zp hiq hip hjp
        simp only [herm_smul_left, herm_add_left, herm_bvec, A_zp hk hip hP, A_zq hk hiq hQ, q]
        ring
  · by_cases hjq : j.val = r + k
    · rw [col_q hk hjq]
      by_cases hip : i.val = r
      · rw [col_p hip]
        have q : Hq k r i j = 1 := Q_pq hip hjq
        simp only [herm_smul_left, herm_smul_right, herm_sub_left, herm_add_right, herm_bvec, star_inv_sqrt_two_bis, e1, e2, e3, e4, q]
        linear_combination 2 * hs
      · by_cases hiq : i.val = r + k
        · rw [col_q hk hiq]
          have q : Hq k r i j = 0 := Q_qz hiq hjp
          simp only [herm_smul_left, herm_smul_right, herm_sub_left, herm_sub_right, herm_bvec, star_inv_sqrt_two_bis, e1, e2, e3, e4, q]
          ring
        · rw [col_o hip hiq]
          have q : Hq k r i j = 0 := Q_zq hip hiq hjq
          simp only [herm_smul_left, herm_sub_left, herm_bvec, A_zp hk hip hP, A_zq hk hiq hQ, q]
          ring
    · rw [col_o hjp hjq]
      by_cases hip : i.val = r
      · rw [col_p hip]
        have q : Hq k r i j = 0 := Q_pz hip hjq
        simp only [herm_smul_right, herm_add_right, herm_bvec, star_inv_sqrt_two_bis, A_pz hk hP hjp, A_qz hk hQ hjq, q]
        ring
      · by_cases hiq : i.val = r + k
        · rw [col_q hk hiq]
          have q : Hq k r i j = 0 := Q_qz hiq hjp
          simp only [herm_smul_right, herm_sub_right, herm_bvec, star_inv_sqrt_two_bis, A_pz hk hP hjp, A_qz hk hQ hjq, q]
          ring
        · rw [col_o hip hiq, herm_bvec, Q_eq_A hip hiq hjp hjq]
end GlobalTheory.CompanionTheory.BmuAdapt
