-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.LIOrb.oM_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:56:31.394492+00:00
-- url     : https://prove2.me/submissions/7ab64156-de47-48a7-8358-da4dddb501b0

import Definitions.hex_02.hex_d0.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_MemSmulTopIff
import Definitions.hex_7e.hex_a7.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_LocalDensityRatioHolds
import Definitions.hex_b2.hex_ca.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SumOrbitsEquivariant
import Definitions.hex_b2.hex_2c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsLatticeOfFibLocNeZeroGood
import Definitions.hex_11.hex_71.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExtHomInjective
import Theorems.hex_25.hex_f1.Thm_Formalism_HermitianLattices_Ext_L3_BallB_IsStep_change
import Theorems.hex_75.hex_52.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_mono
import Theorems.hex_a6.hex_7f.Thm_Formalism_HermitianLattices_Ext_L3_HU_IsE_mono
import Theorems.hex_88.hex_b6.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_relIndex_autSub_ne_zero
import Theorems.hex_bb.hex_85.Thm_Formalism_HermitianLattices_Ext_L3_LocF_le_locF
import Theorems.hex_49.hex_57.Thm_Formalism_HermitianLattices_Ext_L3_LocF_locF_idem
import Theorems.hex_0f.hex_03.Thm_Formalism_HermitianLattices_Ext_L3_LocF_locF_mono
import Theorems.hex_39.hex_66.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_cut_locF
import Theorems.hex_f7.hex_62.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_gmap_locF
import Theorems.hex_b2.hex_a0.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_le_locF
import Theorems.hex_76.hex_e5.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_locF_idem
import Theorems.hex_55.hex_fb.Thm_Formalism_HermitianLattices_Ext_L3_SplitBAux_extOf_mem_isom
import Theorems.hex_2d.hex_14.Thm_Formalism_HermitianLattices_Ext_L3_SplitBAux_gmap_extOf
import Theorems.hex_17.hex_18.Thm_Formalism_HermitianLattices_Ext_L3_StabilizerLattices_isLattice_cut
import Theorems.hex_bd.hex_b9.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsASD_cut
import Theorems.hex_6a.hex_d8.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsLatIn_cut
import Theorems.hex_ca.hex_06.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsSD_cut
import Theorems.hex_e5.hex_6e.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_mono
import Theorems.hex_ec.hex_79.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mono
import Theorems.hex_c3.hex_c2.Thm_P2M_Formalism_HermitianLattices_Ext_L3_VecSplit_isLattice_adjoin_iff__9a69000cf349


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Filter
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.LIOrb
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
variable {V' : Type} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V'] [Module (𝓞 K) V']
  [IsScalarTower (𝓞 K) K V']
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {h' : V' →ₗ⋆[K] V' →ₗ[K] K}
namespace Formalism.HermitianLattices.Ext.L3.LIOrb
theorem _root_.solution (hs : h.IsSymm) (S : VecSplit h h') {M₁ : Submodule (𝓞 K) V}
    (hM₁ : Submodule.IsLattice K M₁) {𝔭 : Ideal (𝓞 F)} (h𝔭 : 𝔭.IsMaximal)
    (hx : S.x₀ ∈ locF 𝔭 M₁) : oM S (locF 𝔭 M₁) ≠ 0 := by
  have hN : Submodule.IsLattice K (S.adjoin (S.cut M₁)) :=
    (S.isLattice_adjoin_iff' _).mpr (StabilizerLattices.isLattice_cut S hM₁)
  have h1 : (autExt S (locF 𝔭 M₁)).relIndex (autExt S (locF 𝔭 (S.adjoin (S.cut M₁)))) ≠ 0 :=
    Subgroup.relIndex_comap_ne_zero (extHom S) (relIndex_autSub_ne_zero h hN hM₁ h𝔭)
  have h2 : autSub h' (S.cut (locF 𝔭 M₁)) ≤ autExt S (locF 𝔭 (S.adjoin (S.cut M₁))) := by
    rintro g' ⟨hg1, hg2⟩
    refine ⟨SplitBAux.extOf_mem_isom hs S hg1, ?_⟩
    change Formalism.HermitianLatticesTheory.gmap (SplitBAux.extOf S g') _ = _
    rw [LocalizedFibreSets.cut_locF, LocalizedFibreSets.gmap_locF] at hg2
    rw [LocalizedFibreSets.gmap_locF, SplitBAux.gmap_extOf S g' rfl]
    have mono : ∀ T T' : Submodule (𝓞 K) V', locF 𝔭 T = locF 𝔭 T' →
        locF 𝔭 (S.adjoin T) ≤ locF 𝔭 (S.adjoin T') := by
      intro T T' e
      rw [← LocalizedFibreSets.locF_idem 𝔭 (S.adjoin T')]
      apply LocF.locF_mono
      unfold VecSplit.adjoin
      refine sup_le ((le_sup_left).trans (LocalizedFibreSets.le_locF 𝔭 _)) ?_
      rw [Submodule.map_le_iff_le_comap]
      intro a ha
      have ha' : a ∈ locF 𝔭 T' := e ▸ LocalizedFibreSets.le_locF 𝔭 T ha
      obtain ⟨s, hs, hsa⟩ := ha'
      refine ⟨s, hs, ?_⟩
      apply Submodule.mem_sup_right
      refine Submodule.mem_map.mpr ⟨s • a, hsa, ?_⟩
      exact LinearMap.map_smul_of_tower _ _ _
    exact le_antisymm (mono _ _ hg2) (mono _ _ hg2.symm)
  intro h0
  exact h1 (Subgroup.relIndex_eq_zero_of_le_right h2 h0)
end Formalism.HermitianLattices.Ext.L3.LIOrb
