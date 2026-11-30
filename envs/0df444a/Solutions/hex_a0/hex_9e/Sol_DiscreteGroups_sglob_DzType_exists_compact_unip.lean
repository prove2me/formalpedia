-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.exists_compact_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:10:49.58534+00:00
-- url     : https://prove2.me/submissions/ec4ac2dd-8ff9-448c-b385-4a1e13eacace

import Mathlib
import Definitions.hex_3e.hex_e7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenMat
import Definitions.hex_48.hex_16.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenCpt
import Theorems.hex_1d.hex_dc.Thm_DiscreteGroups_sglob_DzType_exists_scale
import Theorems.hex_98.hex_84.Thm_DiscreteGroups_sglob_DzType_isClosed_unipB
import Theorems.hex_25.hex_be.Thm_DiscreteGroups_sglob_DzType_diag_conj_apply
import Theorems.hex_6e.hex_45.Thm_DiscreteGroups_sglob_DzType_diag_conj_mem_unipB
import Theorems.hex_ab.hex_38.Thm_DiscreteGroups_sglob_DzType_mem_KO_of_unip
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution (F : Finset (GL (Fin m) k)) (hF : ∀ u ∈ F, u ∈ unipB k (Fin m)) :
    ∃ C : Subgroup (GL (Fin m) k), IsCompact (C : Set (GL (Fin m) k)) ∧ C ≤ unipB k (Fin m) ∧ ∀ u ∈ F, u ∈ C := by
  classical
  obtain ⟨t, ht1, ht⟩ := exists_scale ((F ×ˢ (Finset.univ ×ˢ Finset.univ)).image
    fun x : GL (Fin m) k × Fin m × Fin m => (x.1 : Matrix (Fin m) (Fin m) k) x.2.1 x.2.2)
  let d : GL (Fin m) k := diagT k (Fin m) fun i => t ^ (i : ℕ)
  let C : Subgroup (GL (Fin m) k) := (unipB k (Fin m) ⊓ KO k (Fin m)).map (MulAut.conj d).toMonoidHom
  refine ⟨C, ?_, ?_, fun u hu => ?_⟩
  · rw [Subgroup.coe_map, Subgroup.coe_inf]
    refine (GlobalTheory.SplitFlip.isCompact_KO.inter_left isClosed_unipB).image ?_
    exact (continuous_const.mul continuous_id).mul continuous_const
  · rintro _ ⟨g, hg, rfl⟩
    exact diag_conj_mem_unipB _ hg.1
  · have e : diagT k (Fin m) (fun i => (t ^ (i : ℕ))⁻¹) = d⁻¹ := by rw [← map_inv]; rfl
    have hU : d⁻¹ * u * d ∈ unipB k (Fin m) := by
      have := diag_conj_mem_unipB (fun i => (t ^ (i : ℕ))⁻¹) (hF u hu)
      rwa [e, inv_inv] at this
    have hent : ∀ i j, ((d⁻¹ * u * d : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) i j =
        ((t : k) ^ (i : ℕ))⁻¹ * (u : Matrix (Fin m) (Fin m) k) i j * (t : k) ^ (j : ℕ) := by
      intro i j
      have e2 : d⁻¹ * u * d = diagT k (Fin m) (fun i => (t ^ (i : ℕ))⁻¹) * u *
          (diagT k (Fin m) (fun i => (t ^ (i : ℕ))⁻¹))⁻¹ := by rw [e, inv_inv]
      rw [e2, diag_conj_apply]
      simp
    refine ⟨d⁻¹ * u * d, ⟨hU, mem_KO_of_unip hU fun i j => ?_⟩, ?_⟩
    · rw [hent]
      rcases lt_trichotomy i j with hij | rfl | hij
      · obtain ⟨c, hc⟩ : ∃ c : ℕ, (j : ℕ) = i + (c + 1) := ⟨j - i - 1, by rw [Fin.lt_def] at hij; omega⟩
        have ht0 : (t : k) ^ (i : ℕ) ≠ 0 := pow_ne_zero _ t.ne_zero
        have e3 : ((t : k) ^ (i : ℕ))⁻¹ * (u : Matrix (Fin m) (Fin m) k) i j * (t : k) ^ (j : ℕ) =
            (t : k) ^ c * ((t : k) * (u : Matrix (Fin m) (Fin m) k) i j) := by
          rw [hc, pow_add, pow_succ]
          calc ((t : k) ^ (i : ℕ))⁻¹ * (u : Matrix (Fin m) (Fin m) k) i j * ((t : k) ^ (i : ℕ) * ((t : k) ^ c * t))
              = (((t : k) ^ (i : ℕ))⁻¹ * (t : k) ^ (i : ℕ)) * ((t : k) ^ c * ((t : k) * (u : Matrix (Fin m) (Fin m) k) i j)) := by ring
            _ = _ := by rw [inv_mul_cancel₀ ht0, one_mul]
        rw [e3, map_mul, map_pow]
        exact mul_le_one' (pow_le_one' ht1 c) (ht _ (Finset.mem_image.2 ⟨(u, i, j), by simp [hu], rfl⟩))
      · rw [((mem_unipB _).1 (hF u hu)).2 i, mul_one, inv_mul_cancel₀ (pow_ne_zero _ t.ne_zero), map_one]
      · rw [((mem_unipB _).1 (hF u hu)).1 i j hij]; simp
    · simp [MulAut.conj_apply, d, mul_assoc]
end DiscreteGroups.sglob.DzType
