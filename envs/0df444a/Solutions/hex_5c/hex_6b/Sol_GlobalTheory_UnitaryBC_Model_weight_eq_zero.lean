-- Prove2me | solution 1 for GlobalTheory.UnitaryBC.Model.weight_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:59:59.965932+00:00
-- url     : https://prove2.me/submissions/e5f39247-f646-4548-bb79-cd0cf5de1548

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_44.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__InfOfIsBaseChange_9978331559b55c47
import Theorems.hex_f1.hex_3f.Thm_GlobalTheory_UnitaryBC_Model_sqRep_one
import Theorems.hex_8d.hex_21.Thm_GlobalTheory_UnitaryBC_Model_cEmb_rot
import Theorems.hex_4f.hex_c2.Thm_GlobalTheory_UnitaryBC_Model_rot_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a1.hex_a2.Thm_GlobalTheory_CuspRep_coord_atEmb
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions
open GlobalTheory GlobalTheory.UnitaryBC GlobalTheory.UnitaryBC.Model
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.UnitaryBC.Model
theorem _root_.solution (τ : E →+* ℂ) (lam : DomWeight 1) (h : HasWeightAt (constU E 1) τ lam) : lam.w 0 = 0 := by
  obtain ⟨-, f, h0, hm, hf⟩ := h
  by_contra hk
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra hh
    push Not at hh
    exact h0 (LinearMap.ext hh)
  have h1 := hf ⟨_, rot_mem τ (Real.pi / lam.w 0)⟩ v
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hm v)
  have h2 : ∀ x, RU E 1 x (f v) = f v := fun x => by rw [← hc]; rfl
  rw [sqRep_one, map_smul, h2] at h1
  have h3 := smul_left_injective ℂ hv (h1.trans (one_smul ℂ _).symm)
  change (cEmb τ (rot τ _)).val 0 0 ^ lam.w 0 = 1 at h3
  have hk' : ((lam.w 0 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hk
  rw [cEmb_rot, coord_atEmb, ← Complex.exp_int_mul,
    show ((lam.w 0 : ℤ) : ℂ) * (((Real.pi / lam.w 0 : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I by
      push_cast; field_simp, Complex.exp_pi_mul_I] at h3
  norm_num at h3
end GlobalTheory.UnitaryBC.Model
