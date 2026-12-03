-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.card_fibG_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T06:46:05.961412+00:00
-- url     : https://prove2.me/submissions/eed4d090-2c0c-4a0d-bd0d-04985155c306

import Definitions.hex_b2.hex_ca.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SumOrbitsEquivariant
import Definitions.hex_aa.hex_a8.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_AdjoinIntegralOfNonempty
import Definitions.hex_90.hex_04.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_IsUnimodularAtIffVd
import Definitions.hex_89.hex_88.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsIsomLocFOfVdZero
import Definitions.hex_33.hex_07.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_CardFibGEqProd
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_00.hex_05.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_adjoin_integral_of_nonempty
import Theorems.hex_73.hex_8e.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_card_fibG_eq_card_pi
import Theorems.hex_10.hex_05.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_fibLoc_eq_card
import Theorems.hex_98.hex_e7.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_fibSet_eq_singleton
import Theorems.hex_4e.hex_e8.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_locF_mem_fibSet
import Theorems.hex_cd.hex_1e.Thm_Formalism_HermitianLattices_Ext_L3_VecSplit_isLattice_adjoin_iff
import Theorems.hex_22.hex_16.Thm_Formalism_HermitianLattices_Ext_L3_finite_vd_ne_zero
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
    (hΛ' : Submodule.IsLattice K Λ') :
    (Nat.card (fibG S L Λ') : ℝ) = ∏' 𝔭 : {𝔭 : Ideal (𝓞 F) // 𝔭.IsMaximal}, (fibLoc S L 𝔭.1 Λ' : ℝ) := by
  classical
  by_cases hne : ∀ 𝔭 : {𝔭 : Ideal (𝓞 F) // 𝔭.IsMaximal}, (LocalizedFibreSets.fibSet S L 𝔭.1 Λ').Nonempty
  · have hN : Submodule.IsLattice K (S.adjoin Λ') := (VecSplit.isLattice_adjoin_iff S Λ').2 hΛ'
    have hNi := LocalizedFibreSets.adjoin_integral_of_nonempty hK hF S hLi hne
    obtain ⟨t, ht⟩ : ∃ t : Finset {𝔭 : Ideal (𝓞 F) // 𝔭.IsMaximal},
        ∀ 𝔭 ∉ t, vd h L 𝔭.1 = 0 ∧ vd h (S.adjoin Λ') 𝔭.1 = 0 := by
      have hfin := (finite_vd_ne_zero hK hF hs hd hL hLi).union (finite_vd_ne_zero hK hF hs hd hN hNi)
      refine ⟨hfin.toFinset, fun 𝔭 h𝔭 => ?_⟩
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h𝔭
      exact h𝔭
    have ht1 : ∀ 𝔭 ∉ t, LocalizedFibreSets.fibSet S L 𝔭.1 Λ' = {locF 𝔭.1 (S.adjoin Λ')} := fun 𝔭 h𝔭 =>
      LocalizedFibreSets.fibSet_eq_singleton hK hF hs hd S hL hLi hN hNi 𝔭.2 (ht 𝔭 h𝔭).1 (ht 𝔭 h𝔭).2
    rw [LocalizedFibreSets.card_fibG_eq_card_pi hK hF S hL hΛ' t ht1, Nat.card_pi, Nat.cast_prod,
      tprod_eq_prod (s := t) (fun 𝔭 h𝔭 => by rw [LocalizedFibreSets.fibLoc_eq_card, ht1 𝔭 h𝔭]; simp)]
    rw [← Finset.prod_coe_sort t]
    exact Finset.prod_congr rfl fun 𝔭 _ => by rw [LocalizedFibreSets.fibLoc_eq_card]
  · push Not at hne
    obtain ⟨𝔭, h𝔭⟩ := hne
    have hE : fibG S L Λ' = ∅ := Set.eq_empty_of_forall_notMem fun Λ hΛ => by
      have h1 := LocalizedFibreSets.locF_mem_fibSet hK hF S hΛ 𝔭.2
      rw [h𝔭] at h1
      exact h1
    rw [hE, tprod_of_exists_eq_zero ⟨𝔭, by rw [LocalizedFibreSets.fibLoc_eq_card, h𝔭]; simp⟩]
    simp
end Formalism.HermitianLattices.Ext.L3
