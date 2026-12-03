-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.LocalizedFibreSets.fibSet_eq_singleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:34:45.810063+00:00
-- url     : https://prove2.me/submissions/579f5ffd-c91d-45ac-8111-04c1fb774eb0

import Definitions.hex_b2.hex_ca.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SumOrbitsEquivariant
import Definitions.hex_90.hex_04.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_IsUnimodularAtIffVd
import Definitions.hex_89.hex_88.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsIsomLocFOfVdZero
import Definitions.hex_f0.hex_6e.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExtOfSymmApply
import Definitions.hex_ca.hex_5e.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_UnimodularOfMemGenusOrtho
import Definitions.hex_b5.hex_62.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_InvMemLocROfUnimod
import Theorems.hex_b2.hex_a0.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_le_locF
import Theorems.hex_76.hex_e5.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_locF_idem
import Theorems.hex_39.hex_66.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_cut_locF
import Theorems.hex_2d.hex_0b.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_form_mem_locR_gmap
import Theorems.hex_31.hex_65.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_smul_mem_of_loc_eq
import Theorems.hex_91.hex_ea.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_inv_mem_locR_of_unimod
import Theorems.hex_da.hex_3d.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_exists_max_over
import Theorems.hex_bb.hex_85.Thm_Formalism_HermitianLattices_Ext_L3_LocF_le_locF
import Theorems.hex_49.hex_57.Thm_Formalism_HermitianLattices_Ext_L3_LocF_locF_idem
import Theorems.hex_b2.hex_23.Thm_Formalism_HermitianLattices_Ext_L3_SplitA_mul_mem_locR
import Theorems.hex_4f.hex_42.Thm_Formalism_HermitianLattices_Ext_L3_VecSplit_comb_mem_loc_adjoin_iff
import Theorems.hex_a9.hex_f7.Thm_Formalism_HermitianLattices_Ext_L3_VecSplit_cut_adjoin
import Theorems.hex_b2.hex_41.Thm_Formalism_HermitianLattices_Ext_L3_VecSplit_mem_cut_iff
import Theorems.hex_e0.hex_5e.Thm_Formalism_HermitianLattices_Ext_L3_exists_isom_locF_of_vd_zero
import Theorems.hex_57.hex_1f.Thm_Formalism_HermitianLattices_Ext_L3_isUnimodularAt_iff_vd
import Theorems.hex_69.hex_38.Thm_Formalism_HermitianLattices_Ext_L3_locF_eq_loc
import Theorems.hex_fb.hex_08.Thm_P2M_Formalism_HermitianLattices_Ext_L3_VecSplit_h_x__comb_726bcd8e9864
import Theorems.hex_cc.hex_4e.Thm_P2M_Formalism_HermitianLattices_Ext_L3_VecSplit_x__mem_adjoin_e436df04d130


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
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.LocalizedFibreSets
variable {K F V V' : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F]
  [Algebra F K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {h' : V' →ₗ⋆[K] V' →ₗ[K] K}
namespace Formalism.HermitianLattices.Ext.L3.LocalizedFibreSets
theorem _root_.solution (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) (hF : IsFixF K F) (hs : h.IsSymm)
    (hd : IsTotPosDef h) (S : VecSplit h h') {L : Submodule (𝓞 K) V}
    (hL : Submodule.IsLattice K L) (hLi : Formalism.HermitianLatticesTheory.IsIntegralLat h L) {Λ' : Submodule (𝓞 K) V'}
    (hN : Submodule.IsLattice K (S.adjoin Λ')) (hNi : Formalism.HermitianLatticesTheory.IsIntegralLat h (S.adjoin Λ'))
    {𝔭 : Ideal (𝓞 F)} (h𝔭 : 𝔭.IsMaximal) (hvL : vd h L 𝔭 = 0) (hvN : vd h (S.adjoin Λ') 𝔭 = 0) :
    fibSet S L 𝔭 Λ' = {locF 𝔭 (S.adjoin Λ')} := by
  obtain ⟨P, hP, rfl⟩ := exists_max_over (K := K) h𝔭
  have hUN := (isUnimodularAt_iff_vd hK hF hs hd hN hNi hP).2 hvN
  have hinv := inv_mem_locR_of_unimod hs S hUN
  ext Λ
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, ⟨g, hg, h2⟩, h3, h4⟩
    rw [locF_eq_loc hK hF hP] at h1 h2 h4 ⊢
    ext v
    obtain ⟨c, a, rfl⟩ := S.cover v
    rw [S.comb_mem_loc_adjoin_iff, ← h4, VecSplit.mem_cut_iff]
    constructor
    · intro hv
      have hc : c ∈ Formalism.HermitianLatticesTheory.locR (K := K) P := by
        have h5 : h S.x₀ (c • S.x₀ + S.ι a) ∈ Formalism.HermitianLatticesTheory.locR (K := K) P :=
          form_mem_locR_gmap hLi P hg (h2 ▸ h3) (h2 ▸ hv)
        rw [S.h_x₀_comb] at h5
        have := mul_mem_locR P h5 hinv
        rwa [mul_assoc, mul_inv_cancel₀ S.hx₀, mul_one] at this
      refine ⟨hc, ?_⟩
      have := Λ.sub_mem hv (smul_mem_of_loc_eq h1 hc h3)
      rwa [add_sub_cancel_left] at this
    · rintro ⟨hc, ha⟩
      exact Λ.add_mem (smul_mem_of_loc_eq h1 hc h3) ha
  · rintro rfl
    refine ⟨locF_idem _ _, exists_isom_locF_of_vd_zero hK hF hs hd hL hN hLi hNi h𝔭 hvL hvN,
      le_locF _ _ (S.x₀_mem_adjoin Λ'), ?_⟩
    rw [cut_locF, S.cut_adjoin]
end Formalism.HermitianLattices.Ext.L3.LocalizedFibreSets
