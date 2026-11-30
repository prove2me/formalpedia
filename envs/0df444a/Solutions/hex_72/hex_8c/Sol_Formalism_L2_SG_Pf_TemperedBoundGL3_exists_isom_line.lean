-- Prove2me | solution 1 for Formalism.L2.SG.Pf.TemperedBoundGL3.exists_isom_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:22:47.908969+00:00
-- url     : https://prove2.me/submissions/d517b032-ac03-4d54-8145-e146a0f91dda

import Mathlib
import Definitions.hex_69.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_JordanExists
import Definitions.hex_b2.hex_2c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsLatticeOfFibLocNeZeroGood
import Definitions.hex_0f.hex_77.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_AlgebraMapIntCastSmul
import Definitions.hex_a3.hex_1e.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsSqAbsNormOfInert
import Definitions.hex_db.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_IsHermSemilocalLocRing
import Definitions.hex_cc.hex_6a.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsLocalData
import Definitions.hex_e9.hex_ad.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsOfNormRepCountNeZero
import Definitions.hex_f6.hex_4c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_NormRepCountExtP
import Definitions.hex_25.hex_97.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsLatticeVdLeOne
import Definitions.hex_46.hex_f5.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExtPPowLeSpanSup
import Definitions.hex_3a.hex_c4.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_MemSmulOfMemSmulLocF
import Definitions.hex_00.hex_3f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DivMemLocRingOfVFEq
import Theorems.hex_da.hex_98.Thm_P2M_Formalism_L2_SG_Pf_TemperedBoundGL3____eq_3e5ae5ff3972
import Theorems.hex_1e.hex_69.Thm_P2M_Formalism_L2_SG_Pf_TemperedBoundGL3____ne_zero_0231ee1bf980
import Theorems.hex_7c.hex_52.Thm_Formalism_L2_SG_Pf_TemperedBoundGL3_div_mem_locRing_of_vF_eq
import Theorems.hex_23.hex_e6.Thm_Formalism_L2_SG_Pf_TemperedBoundGL3_exists_norm_one_unit
import Theorems.hex_ad.hex_e5.Thm_Formalism_L2_SG_Pf_TemperedBoundGL3_mem_locF_span_iff
import Theorems.hex_fb.hex_5a.Thm_Formalism_L2_SG_Pf_TemperedBoundGL3_h_smul_smul
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_25.hex_f1.Thm_Formalism_HermitianLattices_Ext_L3_BallB_IsStep_change
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_c4.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_exists_maximal_over
import Theorems.hex_d4.hex_61.Thm_P2M_Formalism_HermitianLattices_Ext_L3_WCA____ne_zero_cf941fa073ca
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TemperedBoundGL3
open Formalism.HermitianLattices.Ext.L3
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
local notation "ι" => algebraMap (𝓞 F) (𝓞 K)
local notation "κ" => algebraMap (𝓞 K) K
variable (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) (hF : IsFixF K F)
include hK hF
variable {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace Formalism.L2.SG.Pf.TemperedBoundGL3
theorem _root_.solution {h : V →ₗ⋆[K] V →ₗ[K] K} (hV : finrank K V = 1) {𝔭 : Ideal (𝓞 F)}
    (h𝔭 : 𝔭.IsMaximal) {x x' : V} {a a' : 𝓞 F}
    (hx : h x x = algebraMap F K (a : F)) (hx' : h x' x' = algebraMap F K (a' : F))
    (ha : a ≠ 0) (ha' : a' ≠ 0) (hv : vF 𝔭 a = vF 𝔭 a') :
    ∃ g ∈ Formalism.HermitianLatticesTheory.isom h, Formalism.HermitianLatticesTheory.gmap g (locF 𝔭 (Submodule.span (𝓞 K) {x})) =
      locF 𝔭 (Submodule.span (𝓞 K) {x'}) := by
  obtain ⟨P, hP, rfl⟩ := exists_maximal_over hK hF h𝔭
  rw [← κι_eq] at hx hx'
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp only [map_zero, LinearMap.zero_apply] at hx
    exact κι_ne_zero ha hx.symm
  obtain ⟨μ, hμ⟩ := (finrank_eq_one_iff_of_nonzero' x hx0).1 hV x'
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hμ
    rw [← hμ] at hx'
    simp only [map_zero, LinearMap.zero_apply] at hx'
    exact κι_ne_zero ha' hx'.symm
  have hN : star μ * μ = κ (ι a') / κ (ι a) := by
    have e := h_smul_smul h μ μ x x
    rw [hμ, hx, hx'] at e
    rw [e]
    field_simp [κι_ne_zero (K := K) ha]
  have hS1 : star μ * μ ∈ WA.locRing P := by
    rw [hN]
    exact div_mem_locRing_of_vF_eq hK hF hP ha ha' hv
  have hS2 : (star μ * μ)⁻¹ ∈ WA.locRing P := by
    rw [hN, inv_div]
    exact div_mem_locRing_of_vF_eq hK hF hP ha' ha hv.symm
  obtain ⟨b, hb, hb1, hb2⟩ := exists_norm_one_unit hK hF hP hμ0 hS1 hS2
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hb
  refine ⟨LinearEquiv.smulOfNeZero K V b hb0, ?_, ?_⟩
  · intro y z
    change h (b • y) (b • z) = h y z
    rw [h_smul_smul, hb, one_mul]
  · ext z
    simp only [Formalism.HermitianLatticesTheory.gmap, Submodule.mem_map, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
      LinearEquiv.smulOfNeZero_apply]
    rw [mem_locF_span_iff hK hF hP x' z]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨c, hc, rfl⟩ := (mem_locF_span_iff hK hF hP x y).1 hy
      refine ⟨b * μ⁻¹ * c, (WA.locRing P).mul_mem hb1 hc, ?_⟩
      rw [← hμ, smul_smul, smul_smul]
      congr 1
      field_simp
    · rintro ⟨c, hc, rfl⟩
      refine ⟨(c * (μ * b⁻¹)) • x,
        (mem_locF_span_iff hK hF hP x _).2 ⟨_, (WA.locRing P).mul_mem hc hb2, rfl⟩, ?_⟩
      rw [← hμ, smul_smul, smul_smul]
      congr 1
      field_simp
end Formalism.L2.SG.Pf.TemperedBoundGL3
