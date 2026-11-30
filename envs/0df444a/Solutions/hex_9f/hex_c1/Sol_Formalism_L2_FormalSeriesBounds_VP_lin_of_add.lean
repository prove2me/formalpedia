-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.lin_of_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:59:29.846053+00:00
-- url     : https://prove2.me/submissions/153db070-78e4-4f56-9a85-2c1871754275

import Definitions.hex_24.hex_e5.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieValCr
import Definitions.hex_18.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_LinearCoeffSubstChainRule
import Theorems.hex_25.hex_f9.Thm_Formalism_L2_FormalSeriesBounds_VP_linear_coeff_eq_coeff_single
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_2f.hex_8a.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_X
import Theorems.hex_65.hex_9d.Thm_Formalism_L2_FormalSeriesBounds_VP_constantCoeff_pair_substitution
import Theorems.hex_d8.hex_2b.Thm_Formalism_L2_FormalSeriesBounds_VP_og
import Theorems.hex_f0.hex_57.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_X
import Theorems.hex_f7.hex_23.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_subst
import Theorems.hex_0e.hex_a5.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_sum
import Theorems.hex_d2.hex_05.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_zeroPt
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_9f.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_pderiv_subst
import Theorems.hex_da.hex_93.Thm_P2M_Formalism_L2_FormalSeriesBounds_VP_subst_add__0bf35129255b
import Theorems.hex_db.hex_e5.Thm_P2M_Formalism_L2_FormalSeriesBounds_VP_subst_zero__0bce5ca5ae89


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {τ τ' : Type}
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution (f : MvPowerSeries (Fin dd) C) (h0 : MvPowerSeries.constantCoeff f = 0)
    (hadd : MvPowerSeries.subst (fun m : Fin dd => (MvPowerSeries.X ((0 : Fin 2), m) + MvPowerSeries.X ((1 : Fin 2), m) : PS C 2 dd)) f =
      MvPowerSeries.subst (fun m : Fin dd => (MvPowerSeries.X ((0 : Fin 2), m) : PS C 2 dd)) f +
        MvPowerSeries.subst (fun m : Fin dd => (MvPowerSeries.X ((1 : Fin 2), m) : PS C 2 dd)) f) :
    f = ∑ j, lin1 f j • (MvPowerSeries.X j : MvPowerSeries (Fin dd) C) := by
  have cS : ∀ m : Fin dd, MvPowerSeries.constantCoeff
      (MvPowerSeries.X ((0 : Fin 2), m) + MvPowerSeries.X ((1 : Fin 2), m) : PS C 2 dd) = 0 := fun m => by
    rw [map_add, cc_X, cc_X, add_zero]
  set K : Fin 2 × Fin dd → MvPowerSeries (Fin dd) C := P2 MvPowerSeries.X (fun _ => 0) with hK
  have cK : ∀ q, MvPowerSeries.constantCoeff (K q) = 0 := constantCoeff_pair_substitution (fun _ => cc_X _) (fun _ => map_zero _)
  have hder : ∀ i, MvPowerSeries.pderiv C i f = MvPowerSeries.C (lin1 f i) := by
    intro i
    have h := congrArg (fun G => MvPowerSeries.subst K (MvPowerSeries.pderiv C ((1 : Fin 2), i) G)) hadd
    beta_reduce at h
    rw [map_add, pderiv_subst (og cS), pderiv_subst (og fun _ => cc_X _), pderiv_subst (og fun _ => cc_X _),
      subst_add' cK, subst_sum cK, subst_sum cK, subst_sum cK] at h
    have h1 : ∀ m, MvPowerSeries.subst K (MvPowerSeries.pderiv C ((1 : Fin 2), i)
        (MvPowerSeries.X ((0 : Fin 2), m) + MvPowerSeries.X ((1 : Fin 2), m) : PS C 2 dd) *
        MvPowerSeries.subst (fun m : Fin dd => (MvPowerSeries.X ((0 : Fin 2), m) + MvPowerSeries.X ((1 : Fin 2), m) : PS C 2 dd))
          (MvPowerSeries.pderiv C m f)) = if m = i then MvPowerSeries.pderiv C i f else 0 := by
      intro m
      rw [map_add, MvPowerSeries.pderiv_X_of_ne (fun hh => by simpa using (Prod.ext_iff.1 hh).1), zero_add]
      by_cases hm : m = i
      · subst hm
        rw [MvPowerSeries.pderiv_X_self, one_mul, subst_subst cS cK, if_pos rfl]
        have : (fun s : Fin dd => MvPowerSeries.subst K
            (MvPowerSeries.X ((0 : Fin 2), s) + MvPowerSeries.X ((1 : Fin 2), s) : PS C 2 dd)) = MvPowerSeries.X := by
          funext s
          rw [subst_add' cK, subst_X cK, subst_X cK]
          show MvPowerSeries.X s + 0 = _
          rw [add_zero]
        rw [this, MvPowerSeries.subst_self]
        rfl
      · rw [MvPowerSeries.pderiv_X_of_ne (fun hh => hm (Prod.ext_iff.1 hh).2), zero_mul, subst_zero' cK, if_neg hm]
    have h2 : ∀ m, MvPowerSeries.subst K (MvPowerSeries.pderiv C ((1 : Fin 2), i)
        (MvPowerSeries.X ((0 : Fin 2), m) : PS C 2 dd) *
        MvPowerSeries.subst (fun m : Fin dd => (MvPowerSeries.X ((0 : Fin 2), m) : PS C 2 dd))
          (MvPowerSeries.pderiv C m f)) = 0 := by
      intro m
      rw [MvPowerSeries.pderiv_X_of_ne (fun hh => by simpa using (Prod.ext_iff.1 hh).1), zero_mul, subst_zero' cK]
    have h3 : ∀ m, MvPowerSeries.subst K (MvPowerSeries.pderiv C ((1 : Fin 2), i)
        (MvPowerSeries.X ((1 : Fin 2), m) : PS C 2 dd) *
        MvPowerSeries.subst (fun m : Fin dd => (MvPowerSeries.X ((1 : Fin 2), m) : PS C 2 dd))
          (MvPowerSeries.pderiv C m f)) = if m = i then MvPowerSeries.C (lin1 f i) else 0 := by
      intro m
      by_cases hm : m = i
      · subst hm
        rw [MvPowerSeries.pderiv_X_self, one_mul, subst_subst (fun _ => cc_X _) cK, if_pos rfl]
        have : (fun s : Fin dd => MvPowerSeries.subst K (MvPowerSeries.X ((1 : Fin 2), s) : PS C 2 dd)) = fun _ => 0 := by
          funext s
          rw [subst_X cK]
          rfl
        rw [this, subst_zeroPt]
        rfl
      · rw [MvPowerSeries.pderiv_X_of_ne (fun hh => hm (Prod.ext_iff.1 hh).2), zero_mul, subst_zero' cK, if_neg hm]
    rw [Finset.sum_congr rfl fun m _ => h1 m, Finset.sum_congr rfl fun m _ => h2 m,
      Finset.sum_congr rfl fun m _ => h3 m, Finset.sum_const_zero, zero_add, Finset.sum_ite_eq', Finset.sum_ite_eq'] at h
    simpa using h
  ext μ
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, MvPowerSeries.coeff_X]
  by_cases hμ : μ = 0
  · subst hμ
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg (fun h => by simpa using congrArg (fun x => x j) h), mul_zero]
  · obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      exact hμ (Finsupp.ext hcon)
    obtain ⟨ν, rfl⟩ : ∃ ν : Fin dd →₀ ℕ, μ = ν + Finsupp.single i 1 :=
      ⟨μ - Finsupp.single i 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))).symm⟩
    have hc := congrArg (MvPowerSeries.coeff ν) (hder i)
    rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_C] at hc
    have hne : ((ν i : C) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (ν i)
    by_cases hν : ν = 0
    · subst hν
      rw [zero_add, Finset.sum_eq_single i]
      · rw [if_pos rfl, mul_one, linear_coeff_eq_coeff_single]
      · intro j _ hj
        rw [if_neg fun h => hj (Finsupp.single_left_injective one_ne_zero h).symm, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hν] at hc
      rw [(mul_eq_zero.1 hc).resolve_right hne]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg, mul_zero]
      intro h
      have hd := congrArg Finsupp.degree h
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at hd
      exact hν ((Finsupp.degree_eq_zero_iff _).1 (by omega))
end Formalism.L2.FormalSeriesBounds.VP
