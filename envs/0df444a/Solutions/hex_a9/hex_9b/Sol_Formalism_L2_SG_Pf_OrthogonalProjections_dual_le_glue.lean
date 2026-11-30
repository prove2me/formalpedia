-- Prove2me | solution 1 for Formalism.L2.SG.Pf.OrthogonalProjections.dual_le_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:53:46.175498+00:00
-- url     : https://prove2.me/submissions/8208525f-52c9-4549-a20c-da2b061c5842

import Mathlib
import Definitions.hex_8e.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FormMemOfDual
import Definitions.hex_5f.hex_5f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DualLeGlue
import Theorems.hex_12.hex_40.Thm_Formalism_L2_SG_Pf_OrthogonalProjections_memW
import Theorems.hex_8b.hex_f9.Thm_Formalism_L2_SG_Pf_OrthogonalProjections_mem_glue_of
import Theorems.hex_57.hex_ce.Thm_Formalism_L2_SG_Pf_OrthogonalProjections_glue_inf_U
import Theorems.hex_1e.hex_0f.Thm_Formalism_L2_SG_Pf_OrthogonalProjections_glue_inf_orthK_eq_locF
import Theorems.hex_8c.hex_0f.Thm_Formalism_L2_SG_Pf_OrthogonalProjections_glue_int
import Theorems.hex_09.hex_76.Thm_Formalism_HermitianLattices_Ext_L3_HU_mk_eq_iff
import Theorems.hex_bb.hex_85.Thm_Formalism_HermitianLattices_Ext_L3_LocF_le_locF
import Theorems.hex_b2.hex_a0.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_le_locF
import Theorems.hex_66.hex_cf.Thm_Formalism_L2_SG_Pf_G6_le_of_isLatIn
import Theorems.hex_14.hex_91.Thm_Formalism_L2_SG_Pf_G6_mem_locF_dualIn
import Theorems.hex_45.hex_47.Thm_Formalism_L2_SG_Pf_G6_prO_add
import Theorems.hex_85.hex_13.Thm_Formalism_L2_SG_Pf_OrthogonalProjections_h_UW
import Theorems.hex_94.hex_e7.Thm_Formalism_L2_SG_Pf_OrthogonalProjections_h_WU
import Theorems.hex_b6.hex_01.Thm_Formalism_L2_SG_Pf_OrthogonalProjections_mem_T_of
import Theorems.hex_ce.hex_d0.Thm_Formalism_L2_SG_Pf_OrthogonalProjections_mk_eq_iff
import Theorems.hex_c5.hex_ab.Thm_Formalism_L2_SG_Pf_OrthogonalProjections_prO_mem
import Theorems.hex_ea.hex_0a.Thm_Formalism_L2_SG_Pf_OrthogonalProjections_prO_symm_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
theorem _root_.solution (hs : h.IsSymm) (hG₀ : Good hc M T 𝔭 Λ₀) (hd₀ : dualF h 𝔭 Λ₀ = Λ₀)
    (hM : IsLatIn U M) (hT : IsLatIn (orthK h U) T) (hP : FP P) (hsurj : Function.Surjective P) :
    dualF h 𝔭 (glue hc T 𝔭 Λ₀ P) ≤ glue hc T 𝔭 Λ₀ P := by
  intro x hx
  have hx' : ∀ z ∈ glue hc T 𝔭 Λ₀ P, h z x ∈ locF 𝔭 (1 : Submodule (𝓞 K) K) := hx
  have hLM : locF 𝔭 M ≤ glue hc T 𝔭 Λ₀ P := by
    intro m hm
    rw [← glue_inf_U hG₀ hd₀ hP] at hm
    exact hm.1
  have hLT : locF 𝔭 T ≤ glue hc T 𝔭 Λ₀ P := by
    intro m hm
    rw [← glue_inf_orthK_eq_locF (P := P) hG₀] at hm
    exact hm.1
  have hxU : prO hc x ∈ locF 𝔭 (dualIn h U M) := by
    apply mem_locF_dualIn hM.1 𝔭 (prO_mem hc x)
    intro m hm
    have hmU := le_of_isLatIn hM m hm
    have e : h m x = h m (prO hc x) + h m (prO hc.symm x) := by rw [← map_add, prO_add]
    rw [h_UW hmU (prO_symm_mem hc x), add_zero] at e
    rw [← e]
    exact hx' m (hLM (LocF.le_locF 𝔭 M hm))
  have hxW : prO hc.symm x ∈ locF 𝔭 (dualIn h (orthK h U) T) := by
    apply mem_locF_dualIn hT.1 𝔭 (prO_symm_mem hc x)
    intro m hm
    have hmW := le_of_isLatIn hT m hm
    have e : h m x = h m (prO hc x) + h m (prO hc.symm x) := by rw [← map_add, prO_add]
    rw [h_WU hs hmW (prO_mem hc x), zero_add] at e
    rw [← e]
    exact hx' m (hLT (LocF.le_locF 𝔭 T hm))
  obtain ⟨y, hy, hyU⟩ := hG₀.oU _ hxU
  obtain ⟨x'', hx''⟩ := Submodule.Quotient.mk_surjective _
    (P (Submodule.Quotient.mk ⟨prO hc.symm y, hG₀.iW y hy⟩))
  have hz := mem_glue_of hG₀ hy x'' hx''
  have hx''W := memW hG₀ x''.2
  have hdW : prO hc.symm x - (x'' : V) ∈ orthK h U := (orthK h U).sub_mem (prO_symm_mem hc x) hx''W
  have hdx : prO hc.symm x - (x'' : V) = x - (prO hc y + x'') := by
    calc prO hc.symm x - (x'' : V) = (prO hc x + prO hc.symm x) - (prO hc x + x'') := by abel
      _ = _ := by rw [prO_add, hyU]
  have hdT : prO hc.symm x - (x'' : V) ∈ locF 𝔭 T := by
    apply mem_T_of hG₀ hd₀ hdW
    intro b' hb'
    obtain ⟨e, he⟩ := hsurj (Submodule.Quotient.mk ⟨b', hb'⟩)
    induction e using Submodule.Quotient.induction_on with
    | H e₀ =>
      obtain ⟨y₁, hy₁, he₀⟩ := hG₀.oW e₀ e₀.2
      have hz₁ : prO hc y₁ + b' ∈ glue hc T 𝔭 Λ₀ P := by
        refine mem_glue_of hG₀ hy₁ ⟨b', hb'⟩ ?_
        rw [← he]
        congr 2
        exact Subtype.ext he₀.symm
      have h1 := hx' _ hz₁
      have h2 := glue_int hs hd₀ hP hz₁ hz
      have := sub_mem h1 h2
      rw [← map_sub, ← hdx, map_add, LinearMap.add_apply, h_UW (prO_mem hc y₁) hdW, zero_add] at this
      exact this
  refine ⟨⟨prO hc.symm x, hxW⟩, rfl, y, hy, ⟨prO hc.symm y, hG₀.iW y hy⟩, rfl, hyU, ?_⟩
  rw [← hx'']
  exact (mk_eq_iff _ _).2 hdT
end Formalism.L2.SG.Pf.OrthogonalProjections
