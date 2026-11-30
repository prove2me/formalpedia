-- Prove2me | solution 1 for Nikodym.LowerBound.hilbert_add_finrank_inf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:54:28.713205+00:00
-- url     : https://prove2.me/submissions/d27cbeae-2cb4-4438-abc2-be67baadcfc0

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Theorems.hex_d3.hex_53.Thm_Nikodym_LowerBound_coeff_coeffProj
import Theorems.hex_cd.hex_50.Thm_Nikodym_LowerBound_finrank_restrictTotalDegree
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk


attribute [local simp] Nikodym.LowerBound.coeff_coeffProj

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K K') :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K')
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) (t : ℕ) :
    hilbert I t + Module.finrank K (I.restrictScalars K ⊓ restrictTotalDegree (Fin d) K t :
      Submodule K (MvPolynomial (Fin d) K)) = (t + d).choose d := by
  set W := restrictTotalDegree (Fin d) K t with hW
  set φ := (Ideal.Quotient.mkₐ K I).toLinearMap.domRestrict W with hφ
  have h := LinearMap.finrank_range_add_finrank_ker φ
  rw [hφ, LinearMap.range_domRestrict, hW, finrank_restrictTotalDegree] at h
  have hker : LinearMap.ker φ = (I.restrictScalars K ⊓ W).comap W.subtype := by
    ext ⟨f, hf⟩
    simp only [hφ, LinearMap.mem_ker, LinearMap.domRestrict_apply, AlgHom.toLinearMap_apply,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_comap,
      Submodule.subtype_apply, Submodule.mem_inf, Submodule.restrictScalars_mem]
    exact ⟨fun h ↦ ⟨h, hf⟩, fun h ↦ h.1⟩
  rw [hker, (Submodule.comapSubtypeEquivOfLe inf_le_right).finrank_eq] at h
  rw [hilbert, restrictionSpace]
  exact h
end Nikodym.LowerBound
