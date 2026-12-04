-- Prove2me | solution 1 for P2M_Formalism_HermitianLattices_Ext_L3_MassProductFormula_repMass_eq_prod_psi__07d69aa016a2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:08:34.07461+00:00
-- url     : https://prove2.me/submissions/3168ffad-f3f9-445e-88be-32afee935e3d

import Definitions.hex_bc.hex_9c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_IsLatticeOfFibReps
import Definitions.hex_6d.hex_01.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SumRegroup
import Theorems.hex_83.hex_d7.Thm_Formalism_HermitianLattices_Ext_L3_MassProductFormula_sum_regroup
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_f6.hex_07.Thm_Formalism_HermitianLattices_Ext_L3_GoodGenusOrbits_exists_locReps
import Theorems.hex_87.hex_92.Thm_Formalism_HermitianLattices_Ext_L3_GoodGenusOrbits_exists_patch
import Theorems.hex_49.hex_57.Thm_Formalism_HermitianLattices_Ext_L3_LocF_locF_idem
import Theorems.hex_84.hex_58.Thm_Formalism_HermitianLattices_Ext_L3_LocalFactorEquality_card_fibG_eq_zero
import Theorems.hex_ae.hex_48.Thm_Formalism_HermitianLattices_Ext_L3_LocalFactorEquality_exists_norm_eq
import Theorems.hex_63.hex_5d.Thm_Formalism_HermitianLattices_Ext_L3_LocalFactorEquality_finite_vF_ne_zero
import Theorems.hex_df.hex_db.Thm_Formalism_HermitianLattices_Ext_L3_LocalFactorEquality_isLattice_of_fibReps
import Theorems.hex_96.hex_76.Thm_Formalism_HermitianLattices_Ext_L3_LocalFactorEquality_psiP_eq
import Theorems.hex_42.hex_9b.Thm_Formalism_HermitianLattices_Ext_L3_LocalFactorEquality_psiP_eq_zero
import Theorems.hex_76.hex_e5.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_locF_idem
import Theorems.hex_17.hex_18.Thm_Formalism_HermitianLattices_Ext_L3_StabilizerLattices_isLattice_cut
import Theorems.hex_bd.hex_b9.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsASD_cut
import Theorems.hex_6a.hex_d8.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsLatIn_cut
import Theorems.hex_ca.hex_06.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsSD_cut
import Theorems.hex_26.hex_45.Thm_Formalism_HermitianLattices_Ext_L3_UnimodularLocalization_fibLoc_locF
import Theorems.hex_c8.hex_8f.Thm_Formalism_HermitianLattices_Ext_L3_UnimodularLocalization_isIntegralLat_cut
import Theorems.hex_50.hex_70.Thm_Formalism_HermitianLattices_Ext_L3_VecSplit_isSymm
import Theorems.hex_07.hex_c7.Thm_Formalism_HermitianLattices_Ext_L3_VecSplit_isTotPosDef
import Theorems.hex_2e.hex_f4.Thm_Formalism_HermitianLattices_Ext_L3_exists_fibReps
import Theorems.hex_4c.hex_da.Thm_Formalism_HermitianLattices_Ext_L3_fibLoc_eq_one
import Theorems.hex_22.hex_16.Thm_Formalism_HermitianLattices_Ext_L3_finite_vd_ne_zero
import Theorems.hex_3e.hex_53.Thm_Formalism_HermitianLattices_Ext_L3_repMass_eq_sum_fib
import Theorems.hex_4b.hex_ab.Thm_P2M_Formalism_HermitianLattices_Ext_L3_GoodPrimeTerms_psiP_eq_one__3fb8a0b564f8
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
open NumberField Module Formalism.HermitianLattices.Ext.L3.SplitA
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.MassProductFormula
variable {K F V V' : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F]
  [Algebra F K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {h' : V' →ₗ⋆[K] V' →ₗ[K] K}
open UnimodularLocalization GoodPrimeTerms GoodGenusOrbits LocalFactorEquality
namespace Formalism.HermitianLattices.Ext.L3.MassProductFormula
theorem _root_.solution (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) (hF : IsFixF K F) (hs : h.IsSymm)
    (hd : IsTotPosDef h) (S : VecSplit h h') {L : Submodule (𝓞 K) V}
    (hL : Submodule.IsLattice K L) (hLi : Formalism.HermitianLatticesTheory.IsIntegralLat h L) {c : ℝ}
    (hc : MassConst K F (finrank K V - 1) c) :
    repMass h L (h S.x₀ S.x₀) =
      c * ∏' 𝔭 : {𝔭 : Ideal (𝓞 F) // 𝔭.IsMaximal}, psiP S L 𝔭.1 := by
  classical
  obtain ⟨s', hs'⟩ := exists_fibReps hK hs hd S hL hLi
  rw [repMass_eq_sum_fib hK hs hd S hL hLi hs']
  by_cases H : ∀ 𝔭 : {𝔭 : Ideal (𝓞 F) // 𝔭.IsMaximal}, ∃ T, fibLoc S L 𝔭.1 T ≠ 0
  · obtain ⟨n, hn⟩ := exists_norm_eq hF hs S hLi H
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact S.hx₀ (by rw [hn]; simp)
    have hA := StabilizerLattices.isLattice_cut S hL
    have hAi := isIntegralLat_cut S hLi
    have f1 := finite_vd_ne_zero hK hF hs hd hL hLi
    have f2 := finite_vF_ne_zero hn0
    have f3 := finite_vd_ne_zero hK hF (S.isSymm hs) (S.isTotPosDef hd) hA hAi
    set Z : Finset {𝔭 : Ideal (𝓞 F) // 𝔭.IsMaximal} :=
      f1.toFinset ∪ f2.toFinset ∪ f3.toFinset with hZ
    have hZL : ∀ 𝔭 ∉ Z, vd h L 𝔭.1 = 0 := by
      intro 𝔭 h𝔭
      by_contra h0
      exact h𝔭 (by simp only [hZ, Finset.mem_union, Set.Finite.mem_toFinset]; exact Or.inl (Or.inl h0))
    have hZn : ∀ 𝔭 ∉ Z, vF 𝔭.1 n = 0 := by
      intro 𝔭 h𝔭
      by_contra h0
      exact h𝔭 (by simp only [hZ, Finset.mem_union, Set.Finite.mem_toFinset]; exact Or.inl (Or.inr h0))
    have hZA : ∀ 𝔭 ∉ Z, vd h' (S.cut L) 𝔭.1 = 0 := by
      intro 𝔭 h𝔭
      by_contra h0
      exact h𝔭 (by simp only [hZ, Finset.mem_union, Set.Finite.mem_toFinset]; exact Or.inr h0)
    choose T hT using H
    obtain ⟨M₀, hM₀, -, -⟩ := exists_patch hK hF S hL hLi hA Z (fun 𝔭 => locF 𝔭.1 (T 𝔭))
      (fun 𝔭 _ => ⟨LocF.locF_idem _ _, by rw [fibLoc_locF]; exact hT 𝔭⟩)
      (fun 𝔭 h𝔭 => by
        rw [fibLoc_eq_one hK hF hs hd S hL hLi hA hAi 𝔭.2 hn (hZL 𝔭 h𝔭) (hZn 𝔭 h𝔭) (hZA 𝔭 h𝔭)]
        exact one_ne_zero)
    have hex := fun 𝔭 => exists_locReps hK hF hs hd S hL hLi hM₀ 𝔭
    rw [sum_regroup hK hF hs hd S hL hLi hc hs' hn hA hAi Z hZL hZn hZA
      (fun 𝔭 => (hex 𝔭).choose) (fun 𝔭 => (hex 𝔭).choose_spec)]
    congr 1
    rw [tprod_eq_prod (s := Z) (fun 𝔭 h𝔭 =>
      psiP_eq_one' hK hF hs hd S hL hLi 𝔭.2 hn (hZL 𝔭 h𝔭) (hZn 𝔭 h𝔭))]
    exact Finset.prod_congr rfl fun 𝔭 _ => (psiP_eq S L 𝔭.1 (hex 𝔭)).symm
  · push Not at H
    obtain ⟨𝔭, H⟩ := H
    rw [tprod_of_exists_eq_zero ⟨𝔭, psiP_eq_zero S L 𝔭.1 H⟩, mul_zero]
    refine Finset.sum_eq_zero fun Λ' hΛ' => ?_
    rw [card_fibG_eq_zero hK hF hs hd S hL hLi (isLattice_of_fibReps S hs' hΛ') 𝔭 (H Λ')]
    simp
end Formalism.HermitianLattices.Ext.L3.MassProductFormula
