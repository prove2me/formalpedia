-- Prove2me | solution 1 for Formalism.L2.SG.Pf.OrthogonalProjections.glue_inf_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:00:32.094758+00:00
-- url     : https://prove2.me/submissions/168d8ae6-9c07-4c12-97d4-b6232c67be03

import Mathlib
import Definitions.hex_8e.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FormMemOfDual
import Definitions.hex_5f.hex_5f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DualLeGlue
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_45.hex_47.Thm_Formalism_L2_SG_Pf_G6_prO_add
import Theorems.hex_9c.hex_6a.Thm_Formalism_L2_SG_Pf_OrthogonalProjections_prO_of_mem_U
import Theorems.hex_26.hex_cf.Thm_Formalism_L2_SG_Pf_OrthogonalProjections_prO_symm_of_mem_U
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero



set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.OrthogonalProjections
open Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.G6
variable {K F V : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F]
  [Algebra F K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {U : Submodule K V} {hc : IsCompl U (orthK h U)}
  {M T Λ Λ₀ : Submodule (𝓞 K) V} {𝔭 : Ideal (𝓞 F)}
  {P : Module.End (𝓞 K) (DiscMod h (orthK h U) T 𝔭)}
namespace Formalism.L2.SG.Pf.OrthogonalProjections
theorem _root_.solution (hG₀ : Good hc M T 𝔭 Λ₀) (hd₀ : dualF h 𝔭 Λ₀ = Λ₀) (hP : FP P) :
    glue hc T 𝔭 Λ₀ P ⊓ U.restrictScalars (𝓞 K) = locF 𝔭 M := by
  ext x
  simp only [Submodule.mem_inf, Submodule.restrictScalars_mem]
  constructor
  · rintro ⟨⟨b, hb, y, hy, c, hcy, hU, hPb⟩, hxU⟩
    have hb0 : b = 0 :=
      Subtype.ext (hb.trans ((prO_symm_of_mem_U (hc' := hc) hxU).trans Submodule.coe_zero.symm))
    rw [hb0, Submodule.Quotient.mk_zero] at hPb
    have hxy : prO hc y = x := by rw [hU, prO_of_mem_U (hc' := hc) hxU]
    have hcW : (c : V) ∈ orthK h U := by
      rw [hcy]
      first
      | exact Submodule.projection_apply_mem _ _ _ _
      | exact Submodule.projection_apply_mem _ _ _
      | exact Submodule.projection_apply_mem _ _
      | (unfold prO; simp)
    have hcO : ∀ u ∈ U, h u (c : V) = 0 := by
      intro u hu
      simp only [orthK, Submodule.mem_iInf, LinearMap.mem_ker] at hcW
      exact hcW u hu
    have hcΛ : (c : V) ∈ Λ₀ := by
      rw [← hd₀]
      intro z hz
      have hzW := hG₀.iW z hz
      obtain ⟨d, hd⟩ := Submodule.Quotient.mk_surjective _
        (P (Submodule.Quotient.mk (⟨prO hc.symm z, hzW⟩ : ↥(locF 𝔭 (dualIn h (orthK h U) T)))))
      have h2 := hP ⟨prO hc.symm z, hzW⟩ c d 0 hd (by rw [Submodule.Quotient.mk_zero]; exact hPb)
      have e : h z (c : V) =
          -(h (d : V) (((0 : ↥(locF 𝔭 (dualIn h (orthK h U) T))) : V)) - h (prO hc.symm z) (c : V)) := by
        have e1 : h z (c : V) = h (prO hc z) (c : V) + h (prO hc.symm z) (c : V) := by
          conv_lhs => rw [← prO_add hc z]
          rw [map_add, LinearMap.add_apply]
        rw [e1, hcO (prO hc z) ?_]
        · simp
        · first
      | exact Submodule.projection_apply_mem _ _ _ _
      | exact Submodule.projection_apply_mem _ _ _
      | exact Submodule.projection_apply_mem _ _
      | (unfold prO; simp)
      rw [e]
      exact Submodule.neg_mem _ h2
    have hxΛ : x ∈ Λ₀ := by
      have e := prO_add hc y
      rw [hxy, ← hcy] at e
      have ex : x = y - (c : V) := eq_sub_of_add_eq e
      rw [ex]
      exact Λ₀.sub_mem hy hcΛ
    rw [← hG₀.cU]
    exact Submodule.mem_inf.2 ⟨hxΛ, hxU⟩
  · intro hx
    have hxΛU : x ∈ Λ₀ ⊓ U.restrictScalars (𝓞 K) := by
      rw [hG₀.cU]
      exact hx
    obtain ⟨hxΛ, hxU⟩ := Submodule.mem_inf.1 hxΛU
    have hxU' : x ∈ U := hxU
    have hps : prO hc.symm x = 0 := prO_symm_of_mem_U (hc' := hc) hxU'
    have hmem : prO hc.symm x ∈ locF 𝔭 (dualIn h (orthK h U) T) := hG₀.iW x hxΛ
    refine ⟨⟨0, Submodule.coe_zero.trans hps.symm, x, hxΛ, ⟨prO hc.symm x, hmem⟩, rfl, rfl, ?_⟩, hxU'⟩
    have hz : (⟨prO hc.symm x, hmem⟩ : ↥(locF 𝔭 (dualIn h (orthK h U) T))) = 0 := Subtype.ext hps
    rw [hz, Submodule.Quotient.mk_zero, map_zero]
end Formalism.L2.SG.Pf.OrthogonalProjections
