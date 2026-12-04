-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Conj.Isotropy.am_mul_hw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:06:00.833503+00:00
-- url     : https://prove2.me/submissions/ba1c1bc4-4212-4b5d-bcb7-775c48debcb7

import Mathlib
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_6e.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ConstantCoeffEv
import Definitions.hex_46.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalBilinearTermProductStatement
import Definitions.hex_ac.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowerSeriesPowPFrobeniusStatement
import Definitions.hex_66.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultiplicationByPFactorsFrobeniusStatement
import Definitions.hex_b9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOneSeriesPFormulaStatement
import Definitions.hex_ff.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowTwoSymplecticRelationStatement
import Definitions.hex_a5.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOnePowTwoCommutationStatement
import Definitions.hex_ff.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaBetaAdjointExact
import Theorems.hex_d6.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_cz_pair
import Theorems.hex_6c.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_pt_noConst
import Theorems.hex_fc.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_ptPow_noConst
import Theorems.hex_89.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_composition_no_constant_term
import Theorems.hex_31.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_ev_pair_ev
import Theorems.hex_46.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_ev_first
import Theorems.hex_78.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_ev_second
import Theorems.hex_8a.hex_c9.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_ev_first_pow
import Theorems.hex_f7.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_ev_second_pow
import Theorems.hex_2c.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_pt_pow_eq
import Theorems.hex_ea.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_ev_comp1_pair
import Theorems.hex_b7.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_composition_assoc_frobenius_point
import Theorems.hex_fd.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_calc_right
import Theorems.hex_3d.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_calc_left
import Theorems.hex_a5.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_calc_map_right
import Theorems.hex_b6.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_calc_map_left
import Theorems.hex_d9.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_axOne_swap
import Theorems.hex_b2.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_axOne_map
import Theorems.hex_4b.hex_6a.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_calc_mul
import Theorems.hex_53.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_calc_swap
import Theorems.hex_8d.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_calc_pow
import Theorems.hex_39.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_bil_map_eq_zero
import Theorems.hex_fe.hex_bd.Thm_GlobalTheory_T_multiplication_by_p_factors_frobenius
import Theorems.hex_c0.hex_9f.Thm_GlobalTheory_T_pow_one_pow_two_commutation
import Theorems.hex_09.hex_58.Thm_GlobalTheory_T_pow_one_series_p_formula
import Theorems.hex_89.hex_9a.Thm_GlobalTheory_T_pow_two_symplectic_relation
import Theorems.hex_57.hex_de.Thm_GlobalTheory_T_power_series_pow_p_frobenius
import Theorems.hex_82.hex_d3.Thm_PositivityTheory_HtPt_Ca_axOne_swap
import Theorems.hex_96.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Germ_ev_mul
import Theorems.hex_3a.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_mul
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_03.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Conj.Isotropy
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.LogPf GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
variable {R : Type} [CommRing R] {d : ℕ}
local notation "P₀" => pt R (n := 2) d 0
local notation "P₁" => pt R (n := 2) d 1
variable {O : Type} [CommRing O] [StarRing O]
namespace GlobalTheory.CompanionTheory.Ar.Conj.Isotropy
theorem _root_.solution {p : ℕ} [Fact p.Prime] [CharP R p] (B : FB R d O) :
    am B p * hw B p = (hw B p).transpose * (bil B.sy 1 1 * hw B p + (am B p).transpose) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hp1 : p ≠ 1 := (Fact.out : p.Prime).ne_one
  obtain ⟨V, hV, hact, hlin⟩ := GlobalTheory.T.multiplication_by_p_factors_frobenius R p d O B
  obtain ⟨g, hg, ha, hgb⟩ := GlobalTheory.T.pow_one_series_p_formula R p d O B
  have c0 : ∀ i, constantCoeff (P₀ i) = 0 := pt_noConst 0
  have c1 : ∀ i, constantCoeff (P₁ i) = 0 := pt_noConst 1
  have u0 : ∀ i, constantCoeff (ptPow R (n := 2) d p 0 i) = 0 := ptPow_noConst hp0 0
  have u1 : ∀ i, constantCoeff (ptPow R (n := 2) d p 1 i) = 0 := ptPow_noConst hp0 1
  have v0 := composition_no_constant_term hV c0
  have v1 := composition_no_constant_term hV c1
  have w0 := composition_no_constant_term hV u0
  have w1 := composition_no_constant_term hV u1
  have hA0 : comp1 (B.A.act (p : O)) P₀ = comp1 V (ptPow R d p 0) := by
    rw [hact, composition_assoc_frobenius_point hp0 c0, pt_pow_eq]
  have hA1 : comp1 (B.A.act (p : O)) P₁ = comp1 V (ptPow R d p 1) := by
    rw [hact, composition_assoc_frobenius_point hp0 c1, pt_pow_eq]
  have hsym : AxOne B.sy := ⟨B.symmetry_zero_fst, B.symmetry_zero_snd⟩
  have hfs : ∀ f : PS R 2 d, f ^ p = ev (n := 2) ![ptPow R d p 0, ptPow R d p 1]
      (MvPowerSeries.map (frobenius R p) f) := by
    intro f
    rw [GlobalTheory.T.power_series_pow_p_frobenius R p d 2 f]
    congr 1
    funext j
    fin_cases j <;> rfl

  obtain ⟨sy', hsy'⟩ : ∃ s, s = ev (n := 2) ![P₁, P₀] B.sy := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s, s = ev (n := 2) ![P₀, comp1 V P₁] B.sy := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ s, s = ev (n := 2) ![P₁, P₀] g := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ s, s = ev (n := 2) ![ptPow R d p 0, P₁] (MvPowerSeries.map (frobenius R p) sy') :=
    ⟨_, rfl⟩
  have axs2 : AxOne s2 := hs2 ▸ (calc_map_right hsym hV).1
  have bs2 : bil s2 1 1 = bil B.sy 1 1 * hw B p := by rw [hs2, (calc_map_right hsym hV).2, hlin]
  have axg1 : AxOne g1 := hg1 ▸ axOne_swap hg
  have bg1 : bil g1 1 1 = (am B p).transpose := by rw [hg1, calc_swap hg, hgb]
  have axsy' : AxOne (MvPowerSeries.map (frobenius R p) sy') :=
    axOne_map _ (hsy' ▸ axOne_swap hsym)
  have axt : AxOne t := ht ▸ (calc_left axsy' hp0 hp1).1
  have bt : bil t 1 1 = 0 := ht ▸ (calc_left axsy' hp0 hp1).2
  obtain ⟨g', hg'⟩ : ∃ s, s = s2 * g1 * t := ⟨_, rfl⟩
  have axg' : AxOne g' := hg' ▸ (calc_mul (calc_mul axs2 axg1).1 axt).1
  have bg' : bil g' 1 1 = bil B.sy 1 1 * hw B p + (am B p).transpose := by
    rw [hg', (calc_mul (calc_mul axs2 axg1).1 axt).2, (calc_mul axs2 axg1).2, bs2, bg1, bt, add_zero]
  have cQ := cz_pair c0 u1
  have hb : pow2 B p = ev (n := 2) ![P₀, ptPow R d p 1] g' := by
    have e1 := GlobalTheory.T.pow_two_symplectic_relation R d O B p
    have f1 : ev (n := 2) ![P₀, comp1 (B.A.act (p : O)) P₁] B.sy =
        ev (n := 2) ![P₀, ptPow R d p 1] s2 := by
      rw [hA1, hs2, ev_pair_ev c0 u1 c0 v1, ev_first c0 u1, ev_comp1_pair hV cQ c1, ev_second c0 u1]
    have f2 : ev (n := 2) ![P₁, P₀] (pow1 B p) = ev (n := 2) ![P₀, ptPow R d p 1] g1 := by
      rw [ha, hg1, ev_pair_ev c1 c0 u0 c1, ev_first_pow p c1 c0, ev_second c1 c0, pt_pow_eq,
        ev_pair_ev c0 u1 c1 c0, ev_first c0 u1, ev_second c0 u1]
    have f3 : sy' ^ p = ev (n := 2) ![P₀, ptPow R d p 1] t := by
      rw [hfs, ht, ev_pair_ev c0 u1 u0 c1, ev_first_pow p c0 u1, ev_second c0 u1, pt_pow_eq]
    have f4 : B.sy ^ p * sy' ^ p = 1 := by rw [← mul_pow, hsy', B.sy_inv, one_pow]
    calc pow2 B p = pow2 B p * (B.sy ^ p * sy' ^ p) := by rw [f4, mul_one]
      _ = pow2 B p * B.sy ^ p * sy' ^ p := (mul_assoc _ _ _).symm
      _ = ev (n := 2) ![P₀, ptPow R d p 1] s2 * ev (n := 2) ![P₀, ptPow R d p 1] g1 *
          ev (n := 2) ![P₀, ptPow R d p 1] t := by rw [e1, f1, f2, f3]
      _ = ev (n := 2) ![P₀, ptPow R d p 1] g' := by rw [hg', ev_mul cQ, ev_mul cQ]

  obtain ⟨g2, hg2⟩ : ∃ s, s = ev (n := 2) ![P₀, comp1 V P₁] g := ⟨_, rfl⟩
  obtain ⟨g3, hg3⟩ : ∃ s, s = ev (n := 2) ![comp1 V P₀, P₁] g' := ⟨_, rfl⟩
  have axg2 : AxOne g2 := hg2 ▸ (calc_map_right hg hV).1
  have bg2 : bil g2 1 1 = am B p * hw B p := by rw [hg2, (calc_map_right hg hV).2, hgb, hlin]
  have axg3 : AxOne g3 := hg3 ▸ (calc_map_left axg' hV).1
  have bg3 : bil g3 1 1 = (hw B p).transpose * (bil B.sy 1 1 * hw B p + (am B p).transpose) := by
    rw [hg3, (calc_map_left axg' hV).2, hlin, bg']
  have cP := cz_pair u0 u1
  have h1 : ev (n := 2) ![P₀, comp1 (B.A.act (p : O)) P₁] (pow1 B p) =
      ev (n := 2) ![ptPow R d p 0, ptPow R d p 1] g2 := by
    rw [hA1, ha, hg2, ev_pair_ev c0 w1 u0 c1, ev_first_pow p c0 w1, ev_second c0 w1, pt_pow_eq,
      ev_pair_ev u0 u1 c0 v1, ev_first u0 u1, ev_comp1_pair hV cP c1, ev_second u0 u1]
  have h2 : ev (n := 2) ![comp1 (B.A.act (p : O)) P₀, P₁] (pow2 B p) =
      ev (n := 2) ![ptPow R d p 0, ptPow R d p 1] g3 := by
    rw [hA0, hb, hg3, ev_pair_ev w0 c1 c0 u1, ev_first w0 c1, ev_second_pow p w0 c1, pt_pow_eq,
      ev_pair_ev u0 u1 v0 c1, ev_comp1_pair hV cP c0, ev_first u0 u1, ev_second u0 u1]
  have hmain : ev (n := 2) ![ptPow R d p 0, ptPow R d p 1]
        (MvPowerSeries.map (frobenius R p) (pow2 B p) * g2) =
      ev (n := 2) ![ptPow R d p 0, ptPow R d p 1]
        (MvPowerSeries.map (frobenius R p) (pow1 B p) * g3) := by
    rw [ev_mul cP, ev_mul cP, ← hfs, ← hfs, ← h1, ← h2]
    exact GlobalTheory.T.pow_one_pow_two_commutation R d O B p p

  have axb : AxOne (pow2 B p) := hb ▸ (calc_right axg' hp0 hp1).1
  have bb : bil (pow2 B p) 1 1 = 0 := hb ▸ (calc_right axg' hp0 hp1).2
  have axa : AxOne (pow1 B p) := ha ▸ (calc_left hg hp0 hp1).1
  have ba : bil (pow1 B p) 1 1 = 0 := ha ▸ (calc_left hg hp0 hp1).2
  have axfb := axOne_map (frobenius R p) axb
  have axfa := axOne_map (frobenius R p) axa
  have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.2 hp0
  have hco := congrArg (fun f => bil f p p) hmain
  rw [calc_pow (calc_mul axfb axg2).1 hp, calc_pow (calc_mul axfa axg3).1 hp, (calc_mul axfb axg2).2,
    (calc_mul axfa axg3).2, bil_map_eq_zero _ bb, bil_map_eq_zero _ ba, zero_add, zero_add, bg2, bg3] at hco
  exact hco
end GlobalTheory.CompanionTheory.Ar.Conj.Isotropy
