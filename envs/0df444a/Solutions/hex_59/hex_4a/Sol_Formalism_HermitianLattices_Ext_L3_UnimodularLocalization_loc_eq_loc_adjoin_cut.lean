-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.UnimodularLocalization.loc_eq_loc_adjoin_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:28:12.618505+00:00
-- url     : https://prove2.me/submissions/2aac9ca8-3183-4b31-80ec-731ad581a923

import Definitions.hex_b5.hex_62.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_InvMemLocROfUnimod
import Definitions.hex_a1.hex_38.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsSmulMem
import Definitions.hex_0f.hex_77.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_AlgebraMapIntCastSmul
import Definitions.hex_73.hex_48.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_LamGEqOneOfOrtho
import Definitions.hex_fc.hex_63.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_NkCountLocF
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_b2.hex_2c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsLatticeOfFibLocNeZeroGood
import Theorems.hex_d3.hex_af.Thm_Formalism_HermitianLatticesTheory_locBasic
import Theorems.hex_97.hex_bd.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_form_mem_locR
import Theorems.hex_31.hex_65.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_smul_mem_of_loc_eq
import Theorems.hex_b2.hex_23.Thm_Formalism_HermitianLattices_Ext_L3_SplitA_mul_mem_locR
import Theorems.hex_bd.hex_b9.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsASD_cut
import Theorems.hex_6a.hex_d8.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsLatIn_cut
import Theorems.hex_ca.hex_06.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsSD_cut
import Theorems.hex_4f.hex_42.Thm_Formalism_HermitianLattices_Ext_L3_VecSplit_comb_mem_loc_adjoin_iff
import Theorems.hex_b2.hex_41.Thm_Formalism_HermitianLattices_Ext_L3_VecSplit_mem_cut_iff
import Theorems.hex_fb.hex_08.Thm_P2M_Formalism_HermitianLattices_Ext_L3_VecSplit_h_x__comb_726bcd8e9864


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.HermitianLattices.Ext.L3.SplitA
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.UnimodularLocalization
variable {K F V V' : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F]
  [Algebra F K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {h' : V' →ₗ⋆[K] V' →ₗ[K] K}
namespace Formalism.HermitianLattices.Ext.L3.UnimodularLocalization
theorem _root_.solution (S : VecSplit h h') {P : Ideal (𝓞 K)} (hP : P.IsPrime)
    {B : Submodule (𝓞 K) V} (hBi : Formalism.HermitianLatticesTheory.IsIntegralLat h B)
    (hx : S.x₀ ∈ Formalism.HermitianLatticesTheory.loc (K := K) P B)
    (hn' : (h S.x₀ S.x₀)⁻¹ ∈ Formalism.HermitianLatticesTheory.locR (K := K) P) :
    Formalism.HermitianLatticesTheory.loc (K := K) P B = Formalism.HermitianLatticesTheory.loc (K := K) P (S.adjoin (S.cut B)) := by
  obtain ⟨hloc, -⟩ := Formalism.HermitianLatticesTheory.locBasic (𝓞 K) K V Formalism.HermitianLatticesTheory.genusCovol_hinj
  have hidem : Formalism.HermitianLatticesTheory.loc (K := K) P (Formalism.HermitianLatticesTheory.loc (K := K) P B) = Formalism.HermitianLatticesTheory.loc (K := K) P B :=
    (hloc P hP B B).2.2.1
  apply le_antisymm
  · intro b hb
    obtain ⟨c, a, rfl⟩ := S.cover b
    have hc : c ∈ Formalism.HermitianLatticesTheory.locR (K := K) P := by
      have h1 := LocalizedFibreSets.form_mem_locR hBi P hx hb
      rw [S.h_x₀_comb] at h1
      have := mul_mem_locR P h1 hn'
      rwa [mul_assoc, mul_inv_cancel₀ S.hx₀, mul_one] at this
    rw [S.comb_mem_loc_adjoin_iff]
    refine ⟨hc, ?_⟩
    have h2 : S.ι a ∈ Formalism.HermitianLatticesTheory.loc (K := K) P B := by
      have h3 := Submodule.sub_mem _ hb (LocalizedFibreSets.smul_mem_of_loc_eq hidem hc hx)
      rwa [add_sub_cancel_left] at h3
    obtain ⟨s, hs', h4⟩ := h2
    refine ⟨s, hs', ?_⟩
    rw [VecSplit.mem_cut_iff, LinearMap.map_smul_of_tower]
    exact h4
  · rw [← hidem]
    apply (hloc P hP _ _).2.1
    unfold VecSplit.adjoin
    refine sup_le ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff]; exact hx
    · rw [Submodule.map_le_iff_le_comap]
      intro a ha
      exact (hloc P hP B B).1 ha
end Formalism.HermitianLattices.Ext.L3.UnimodularLocalization
