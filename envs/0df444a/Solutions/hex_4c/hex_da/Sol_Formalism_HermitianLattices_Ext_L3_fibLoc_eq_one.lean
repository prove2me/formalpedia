-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.fibLoc_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T06:46:11.627288+00:00
-- url     : https://prove2.me/submissions/a60362e9-0220-485f-b5b9-97a81054c847

import Definitions.hex_b2.hex_ca.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SumOrbitsEquivariant
import Definitions.hex_aa.hex_a8.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_AdjoinIntegralOfNonempty
import Definitions.hex_90.hex_04.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_IsUnimodularAtIffVd
import Definitions.hex_89.hex_88.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsIsomLocFOfVdZero
import Definitions.hex_33.hex_07.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_CardFibGEqProd
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_da.hex_3d.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_exists_max_over
import Theorems.hex_10.hex_05.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_fibLoc_eq_card
import Theorems.hex_98.hex_e7.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_fibSet_eq_singleton
import Theorems.hex_f0.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_isIntegralLat_adjoin
import Theorems.hex_7d.hex_23.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_notMem_of_vF_zero
import Theorems.hex_94.hex_98.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_unimod_adjoin
import Theorems.hex_cd.hex_1e.Thm_Formalism_HermitianLattices_Ext_L3_VecSplit_isLattice_adjoin_iff
import Theorems.hex_50.hex_70.Thm_Formalism_HermitianLattices_Ext_L3_VecSplit_isSymm
import Theorems.hex_07.hex_c7.Thm_Formalism_HermitianLattices_Ext_L3_VecSplit_isTotPosDef
import Theorems.hex_57.hex_1f.Thm_Formalism_HermitianLattices_Ext_L3_isUnimodularAt_iff_vd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply



set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3
variable {K F V V' : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F]
  [Algebra F K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {h' : V' →ₗ⋆[K] V' →ₗ[K] K}
namespace Formalism.HermitianLattices.Ext.L3
theorem _root_.solution (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) (hF : IsFixF K F) (hs : h.IsSymm)
    (hd : IsTotPosDef h) (S : VecSplit h h') {L : Submodule (𝓞 K) V}
    (hL : Submodule.IsLattice K L) (hLi : Formalism.HermitianLatticesTheory.IsIntegralLat h L) {Λ' : Submodule (𝓞 K) V'}
    (hΛ' : Submodule.IsLattice K Λ') (hΛi : Formalism.HermitianLatticesTheory.IsIntegralLat h' Λ') {𝔭 : Ideal (𝓞 F)}
    (h𝔭 : 𝔭.IsMaximal) {n : 𝓞 F} (hn : h S.x₀ S.x₀ = algebraMap F K (n : F))
    (hvL : vd h L 𝔭 = 0) (hvn : vF 𝔭 n = 0) (hvΛ : vd h' Λ' 𝔭 = 0) : fibLoc S L 𝔭 Λ' = 1 := by
  classical
  rw [LocalizedFibreSets.fibLoc_eq_card]
  have hN : Submodule.IsLattice K (S.adjoin Λ') := (VecSplit.isLattice_adjoin_iff S Λ').2 hΛ'
  have hmk : algebraMap (𝓞 K) K (algebraMap (𝓞 F) (𝓞 K) n) = algebraMap F K (n : F) := rfl
  have hn1 : h S.x₀ S.x₀ ∈ (1 : Submodule (𝓞 K) K) := by
    rw [hn, ← hmk]
    exact Submodule.mem_one.2 ⟨_, rfl⟩
  have hNi : Formalism.HermitianLatticesTheory.IsIntegralLat h (S.adjoin Λ') := LocalizedFibreSets.isIntegralLat_adjoin hs S hn1 hΛi
  obtain ⟨P, hP, hPc⟩ := LocalizedFibreSets.exists_max_over (K := K) h𝔭
  have hne : algebraMap F K (n : F) ≠ 0 := by
    rw [← hn]
    exact S.hx₀
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hne (by simp)
  have hnP : n ∉ 𝔭 := LocalizedFibreSets.notMem_of_vF_zero h𝔭 hn0 hvn
  have hmP : algebraMap (𝓞 F) (𝓞 K) n ∉ P := by
    intro hm
    apply hnP
    rw [← hPc]
    exact hm
  have hvN : vd h (S.adjoin Λ') 𝔭 = 0 := by
    rw [← hPc, ← isUnimodularAt_iff_vd hK hF hs hd hN hNi hP]
    refine LocalizedFibreSets.unimod_adjoin hs S ?_ ?_ ?_
    · show ∃ s ∈ Formalism.HermitianLatticesTheory.hcompl (K := K) P, s • h S.x₀ S.x₀ ∈ (1 : Submodule (𝓞 K) K)
      exact ⟨1, Submonoid.one_mem _, by simpa using hn1⟩
    · show ∃ s ∈ Formalism.HermitianLatticesTheory.hcompl (K := K) P, s • (h S.x₀ S.x₀)⁻¹ ∈ (1 : Submodule (𝓞 K) K)
      refine ⟨algebraMap (𝓞 F) (𝓞 K) n, Submonoid.subset_closure ⟨hmP, ?_⟩, ?_⟩
      · intro t ht
        have hst : star (algebraMap F K (n : F)) = algebraMap F K (n : F) := (hF _).2 ⟨_, rfl⟩
        rw [hmk, hst, ← hmk] at ht
        rw [FaithfulSMul.algebraMap_injective (𝓞 K) K ht]
        exact hmP
      · rw [Algebra.smul_def, hmk, hn, mul_inv_cancel₀ hne]
        exact Submodule.mem_one.2 ⟨1, map_one _⟩
    · rw [isUnimodularAt_iff_vd hK hF (S.isSymm hs) (S.isTotPosDef hd) hΛ' hΛi hP, hPc]
      exact hvΛ
  rw [LocalizedFibreSets.fibSet_eq_singleton hK hF hs hd S hL hLi hN hNi h𝔭 hvL hvN]
  simp
end Formalism.HermitianLattices.Ext.L3
