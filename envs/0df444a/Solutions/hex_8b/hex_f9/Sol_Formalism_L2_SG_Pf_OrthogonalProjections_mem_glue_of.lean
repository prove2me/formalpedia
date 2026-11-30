-- Prove2me | solution 1 for Formalism.L2.SG.Pf.OrthogonalProjections.mem_glue_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:11:26.956993+00:00
-- url     : https://prove2.me/submissions/c34d83b2-6721-4771-b8b9-6c7e6cb51d87

import Mathlib
import Definitions.hex_8e.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FormMemOfDual
import Definitions.hex_5f.hex_5f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DualLeGlue
import Theorems.hex_12.hex_40.Thm_Formalism_L2_SG_Pf_OrthogonalProjections_memW
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_1e.hex_dd.Thm_Formalism_L2_SG_Pf_G6_prO_apply
import Theorems.hex_e5.hex_29.Thm_Formalism_L2_SG_Pf_OrthogonalProjections_orth_projection_of_mem_compl
import Theorems.hex_83.hex_e5.Thm_Formalism_L2_SG_Pf_OrthogonalProjections_orth_projection_symm_of_mem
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
theorem _root_.solution (hG₀ : Good hc M T 𝔭 Λ₀) {y : V} (hy : y ∈ Λ₀)
    (x' : ↥(locF 𝔭 (dualIn h (orthK h U) T)))
    (hx' : Submodule.Quotient.mk x' = P (Submodule.Quotient.mk ⟨prO hc.symm y, hG₀.iW y hy⟩)) :
    prO hc y + x' ∈ glue hc T 𝔭 Λ₀ P := by
  have hx'W : (x' : V) ∈ orthK h U := memW hG₀ x'.2
  have hyU : prO hc y ∈ U := by
    first
    | exact Submodule.projection_apply_mem _ _ _ _
    | exact Submodule.projection_apply_mem _ _ _
    | exact Submodule.projection_apply_mem _ _
    | (unfold prO; simp)
  have h0 : prO hc.symm (prO hc y) = 0 := by
    first
    | exact prO_symm_of_mem_U hyU
    | (rw [prO_apply]; simp [hyU])
    | (unfold prO; simp [hyU])
  refine ⟨x', ?_, y, hy, ⟨prO hc.symm y, hG₀.iW y hy⟩, rfl, ?_, hx'⟩
  · rw [map_add, orth_projection_symm_of_mem (hc' := hc) hx'W, h0, zero_add]
  · rw [map_add, prO_of_mem_U (hc' := hc) hyU, orth_projection_of_mem_compl (hc' := hc) hx'W, add_zero]
end Formalism.L2.SG.Pf.OrthogonalProjections
