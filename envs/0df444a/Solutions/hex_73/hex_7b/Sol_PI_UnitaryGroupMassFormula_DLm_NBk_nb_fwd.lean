-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.NBk.nb_fwd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:38:47.046288+00:00
-- url     : https://prove2.me/submissions/17fd14e2-ed20-4d58-b8a4-69469f8930db

import Definitions.hex_20.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundVDefs
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV
import Theorems.hex_92.hex_03.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_uh_entry
import Theorems.hex_b9.hex_45.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_sum_split
import Theorems.hex_30.hex_53.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_cases3
import Theorems.hex_89.hex_7e.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_piI_eI
import Theorems.hex_46.hex_3b.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_piI_wI
import Theorems.hex_6c.hex_e5.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_piI_esI
import Theorems.hex_be.hex_f5.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_epsI_eI
import Theorems.hex_e1.hex_3c.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_epsI_esI
import Theorems.hex_bf.hex_86.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_epsI_wI
import Theorems.hex_3c.hex_63.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_hW_sq
import Theorems.hex_6c.hex_ff.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_wI_inj
import Theorems.hex_89.hex_2b.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_eI_ne_wI
import Theorems.hex_3e.hex_16.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_eI_ne_esI
import Theorems.hex_36.hex_1f.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_wI_ne_esI
import Theorems.hex_98.hex_22.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_star_ite_one_zero
import Theorems.hex_cf.hex_54.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_Hpk_es
import Theorems.hex_20.hex_5a.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_Hpk_ws
import Theorems.hex_7c.hex_30.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_Hpk_ss
import Theorems.hex_c3.hex_cc.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_ee
import Theorems.hex_c3.hex_43.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_we
import Theorems.hex_aa.hex_8f.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_se
import Theorems.hex_01.hex_ca.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_ew
import Theorems.hex_f3.hex_db.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_ww
import Theorems.hex_a0.hex_65.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_sw
import Theorems.hex_a0.hex_08.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_es
import Theorems.hex_8e.hex_30.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_ws
import Theorems.hex_0d.hex_c0.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_ss
import Theorems.hex_14.hex_e0.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_X_herm
import Theorems.hex_24.hex_61.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_mid_sum
import Theorems.hex_d5.hex_29.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_mulVec_bvec
import Theorems.hex_6a.hex_38.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_um_lt
import Theorems.hex_5a.hex_3c.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_fvec_lt
import Theorems.hex_48.hex_87.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_fvec_last
import Theorems.hex_fd.hex_4d.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_gz_eI
import Theorems.hex_24.hex_17.Thm_Formalism_QuantumDeterminants_BruhatBigCell_mulVec_bvec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
noncomputable section
namespace PI.UnitaryGroupMassFormula.DLm
namespace NBk
variable {k r : ℕ}
variable (Bm : Matrix (Fin r) (Fin (k + 1)) ℂ) (S : Matrix (Fin r) (Fin r) ℂ)
private theorem fin_eq_eI_or_wI_or_esI (i : Fin (2 * r + k + 1)) :
    (∃ a, i = eI k r a) ∨ (∃ j, i = wI k r j) ∨ (∃ a, i = esI k r a) :=
  cases3 (P := fun i => (∃ a, i = eI k r a) ∨ (∃ j, i = wI k r j) ∨ (∃ a, i = esI k r a))
    (fun a => Or.inl ⟨a, rfl⟩) (fun j => Or.inr (Or.inl ⟨j, rfl⟩)) (fun a => Or.inr (Or.inr ⟨a, rfl⟩)) i
end NBk
end PI.UnitaryGroupMassFormula.DLm
end
end

set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm
open PI.UnitaryGroupMassFormula.DLm.NBk
variable {k r : ℕ}
variable (Bm : Matrix (Fin r) (Fin (k + 1)) ℂ) (S : Matrix (Fin r) (Fin r) ℂ)
omit Bm S
namespace PI.UnitaryGroupMassFormula.DLm.NBk
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (n : B.Mat k r) (hn : n ∈ C2.N0set k r z) :
    ∃ (Bm : Matrix (Fin r) (Fin (k + 1)) ℂ) (S : Matrix (Fin r) (Fin r) ℂ),
      Bm *ᵥ zW k r z = 0 ∧ Sᴴ = -S ∧ n = unipotentBlockMatrix k r Bm S := by
  have hzW : inWb k r z := hz.1
  have hu : C2.uMap k r z n = 1 := hn.2
  have hN : n ∈ Nset k r := hn.1
  have hU : nᴴ * Hpk k r * n = Hpk k r := hN.1
  have hcol := hN.2.1
  have hmid := hN.2.2
  have hE : ∀ p q, ∑ i, star (n i p) * (epsI k r i * n (piI k r i) q) = Hpk k r p q := by
    intro p q
    have h := congrFun (congrFun hU p) q
    rwa [uh_entry] at h
  have hee : ∀ a b : Fin r, n (eI k r a) (eI k r b) = if a = b then 1 else 0 := by
    intro a b
    have h1 := congrFun (congrFun hu ⟨a.val, by omega⟩) ⟨b.val, by omega⟩
    rw [um_lt, fvec_lt, mulVec_bvec, Matrix.one_apply] at h1
    rw [h1]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg hab, if_neg]
      intro h; exact hab (Fin.ext (by simpa using congrArg Fin.val h))
  have hlast : ∀ a : Fin r, (n *ᵥ z) (eI k r a) = 0 := by
    intro a
    have h1 := congrFun (congrFun hu ⟨a.val, by omega⟩) (Fin.last r)
    rw [um_lt, fvec_last, Matrix.one_apply, if_neg] at h1
    · exact h1
    · intro h
      have h2 := congrArg Fin.val h
      simp only [Fin.val_last, Fin.val_mk] at h2
      have := a.isLt
      omega
  obtain ⟨B0, hB0⟩ : ∃ B0 : Matrix (Fin r) (Fin (k + 1)) ℂ, ∀ a j, B0 a j = n (eI k r a) (wI k r j) :=
    ⟨Matrix.of fun a j => n (eI k r a) (wI k r j), fun _ _ => rfl⟩
  obtain ⟨C0, hC0⟩ : ∃ C0 : Matrix (Fin r) (Fin r) ℂ, ∀ a b, C0 a b = n (eI k r a) (esI k r b) :=
    ⟨Matrix.of fun a b => n (eI k r a) (esI k r b), fun _ _ => rfl⟩
  obtain ⟨S0, hS0⟩ : ∃ S0 : Matrix (Fin r) (Fin r) ℂ,
      ∀ a b, S0 a b = C0 a b + (1 / 2 : ℂ) * (B0 * Matrix.diagonal (hW k) * B0ᴴ) a b :=
    ⟨C0 + (1 / 2 : ℂ) • (B0 * Matrix.diagonal (hW k) * B0ᴴ), fun a b => by
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]⟩
  have hwe : ∀ j b, n (wI k r j) (eI k r b) = 0 := by
    intro j b
    have := b.isLt
    rw [hcol b (wI k r j) (by rw [wI_val]; omega), if_neg (eI_ne_wI b j).symm]
  have hse : ∀ a b, n (esI k r a) (eI k r b) = 0 := by
    intro a b
    have := a.isLt
    have := b.isLt
    rw [hcol b (esI k r a) (by rw [esI_val]; omega), if_neg (eI_ne_esI b a).symm]
  have hww : ∀ i j, n (wI k r i) (wI k r j) = if i = j then 1 else 0 := by
    intro i j
    have := i.isLt
    have := j.isLt
    rw [hmid (wI k r i) (wI k r j) (by rw [wI_val]; omega) (by rw [wI_val]; omega) (by rw [wI_val]; omega)]
    simp only [wI_inj]
  have hsw : ∀ a j, n (esI k r a) (wI k r j) = 0 := by
    intro a j
    have := a.isLt
    have := j.isLt
    rw [hmid (esI k r a) (wI k r j) (by rw [wI_val]; omega) (by rw [wI_val]; omega)
      (by rw [esI_val]; omega), if_neg (wI_ne_esI j a).symm]
  have hss : ∀ a b, n (esI k r a) (esI k r b) = if a = b then 1 else 0 := by
    intro a b
    have h := hE (eI k r a) (esI k r b)
    rw [sum_split] at h
    simp only [piI_eI, piI_wI, piI_esI, epsI_eI, epsI_wI, epsI_esI, one_mul, hee, hwe, hse, star_ite_one_zero,
      star_zero, zero_mul, ite_mul, Finset.sum_const_zero, add_zero, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Hpk_es] at h
    exact h
  have hws : ∀ j b, n (wI k r j) (esI k r b) = -(hW k j) * star (B0 b j) := by
    intro j b
    have h := hE (wI k r j) (esI k r b)
    rw [sum_split] at h
    simp only [piI_eI, piI_wI, piI_esI, epsI_eI, epsI_wI, epsI_esI, one_mul, hss, hww, hsw, star_ite_one_zero,
      star_zero, zero_mul, mul_zero, mul_one, ite_mul, mul_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Hpk_ws] at h
    rw [hB0]
    linear_combination (hW k j) * h - n (wI k r j) (esI k r b) * hW_sq j
  have hcm : ∀ a b, C0 a b + star (C0 b a) + (B0 * Matrix.diagonal (hW k) * B0ᴴ) a b = 0 := by
    intro a b
    have h := hE (esI k r a) (esI k r b)
    rw [sum_split] at h
    simp only [piI_eI, piI_wI, piI_esI, epsI_eI, epsI_wI, epsI_esI, one_mul, hss, hws, star_ite_one_zero,
      mul_one, mul_zero, zero_mul, ite_mul, mul_ite, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Hpk_ss] at h
    rw [mid_sum] at h
    rw [hC0, hC0]
    linear_combination h
  have h12 : star (1 / 2 : ℂ) = 1 / 2 := by simp
  refine ⟨B0, S0, ?_, ?_, ?_⟩
  · funext a
    have h := hlast a
    rw [gz_eI hzW] at h
    simp only [Matrix.mulVec, dotProduct, zW, hB0, Pi.zero_apply]
    exact h
  · ext a b
    rw [Matrix.conjTranspose_apply, Matrix.neg_apply, hS0, hS0, star_add, star_mul', X_herm, h12]
    linear_combination hcm a b
  · ext p q
    rcases fin_eq_eI_or_wI_or_esI p with ⟨a, rfl⟩ | ⟨j, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases fin_eq_eI_or_wI_or_esI q with ⟨b, rfl⟩ | ⟨i, rfl⟩ | ⟨b, rfl⟩
    · rw [nb_ee, hee]
    · rw [nb_ew, hB0]
    · rw [nb_es]
      simp only [cmOf, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hS0, hC0]
      ring
    · rw [nb_we, hwe]
    · rw [nb_ww, hww]
    · rw [nb_ws, hws]
    · rw [nb_se, hse]
    · rw [nb_sw, hsw]
    · rw [nb_ss, hss]
end PI.UnitaryGroupMassFormula.DLm.NBk
