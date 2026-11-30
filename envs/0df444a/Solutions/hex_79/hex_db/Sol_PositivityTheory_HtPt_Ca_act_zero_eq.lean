-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.act_zero_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:07:19.622232+00:00
-- url     : https://prove2.me/submissions/b4807f4a-1725-46c6-8ad4-d60e75827ffb

import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Theorems.hex_c7.hex_1f.Thm_PositivityTheory_HtPt_Ca_rho_add
import Theorems.hex_24.hex_34.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_ev_swap__ca766616f6db
import Theorems.hex_35.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_hasSubst_ev
import Theorems.hex_c6.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_ev_zero_left
import Theorems.hex_6b.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_ev_zero_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ca
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing (eXv eZ swE coeff_ev_zero_left coeff_ev_zero_right coeff_ev_swap')
variable {R : Type} [CommRing R] {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O]
namespace PositivityTheory.HtPt.Ca
theorem _root_.solution (B : FB R d O) : B.A.act 0 = 0 := by
  have hc : ∀ i, constantCoeff (B.A.act 0 i) = 0 := B.A.const 0
  have hidem : B.A.act 0 = comp1 (B.A.act 0) (B.A.act 0) := by
    rw [← B.A.mul_act, mul_zero]
  have hlin : ∀ i j, coeff (Finsupp.single ((0 : Fin 1), j) 1) (B.A.act 0 i) = 0 := by
    have h := rho_add B 0 0
    rw [add_zero] at h
    have h0 : rho B 0 = 0 := by simpa using h
    intro i j
    exact congrFun (congrFun h0 i) j
  have hdeg1 : ∀ e : Fin 1 × Fin d →₀ ℕ, Finsupp.degree e = 1 → ∃ t, e = Finsupp.single t 1 := by
    intro e he
    obtain ⟨t, ht⟩ : ∃ t, e t ≠ 0 := by
      by_contra hne
      push_neg at hne
      have : e = 0 := Finsupp.ext hne
      simp [this] at he
    refine ⟨t, ?_⟩
    have hle : Finsupp.single t 1 ≤ e := by
      intro s
      rw [Finsupp.single_apply]
      split_ifs with hs
      · subst hs
        omega
      · exact Nat.zero_le _
    have hsum := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
    rw [map_add, Finsupp.degree_single, he] at hsum
    have hz : Finsupp.degree (e - Finsupp.single t 1) = 0 := by omega
    rw [Finsupp.degree_eq_zero_iff, tsub_eq_zero_iff_le] at hz
    exact le_antisymm hz hle
  have hord : ∀ i, (2 : ℕ∞) ≤ (B.A.act 0 i).order := by
    intro i
    apply MvPowerSeries.le_order
    intro e he
    have he' : Finsupp.degree e < 2 := by exact_mod_cast he
    rcases Nat.lt_succ_iff_lt_or_eq.mp he' with h0 | h1
    · rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at h0
      subst h0
      simpa using hc i
    · obtain ⟨⟨q, j⟩, rfl⟩ := hdeg1 e h1
      have hq : q = 0 := Subsingleton.elim _ _
      subst hq
      exact hlin i j
  have hsubst : HasSubst (fun p : Fin 1 × Fin d => (![B.A.act 0] : Fin 1 → Pt R 1 d) p.1 p.2) :=
    hasSubst_ev ![B.A.act 0] (by
      intro j l
      fin_cases j
      exact hc l)
  have hstep : ∀ i, (⨅ i, (B.A.act 0 i).order) * (⨅ i, (B.A.act 0 i).order) ≤
      (B.A.act 0 i).order := by
    intro i
    have hsub := MvPowerSeries.le_order_subst hsubst (B.A.act 0 i)
    have heq : subst (fun p : Fin 1 × Fin d => (![B.A.act 0] : Fin 1 → Pt R 1 d) p.1 p.2)
        (B.A.act 0 i) = B.A.act 0 i := by
      conv_rhs => rw [hidem]
      rfl
    rw [heq] at hsub
    refine le_trans ?_ hsub
    have h1 : (⨅ i, (B.A.act 0 i).order) ≤
        ⨅ p : Fin 1 × Fin d, ((![B.A.act 0] : Fin 1 → Pt R 1 d) p.1 p.2).order := by
      refine le_iInf fun p => ?_
      have hp : (![B.A.act 0] : Fin 1 → Pt R 1 d) p.1 = B.A.act 0 := by
        rw [Subsingleton.elim p.1 0]
        rfl
      rw [hp]
      exact iInf_le _ p.2
    exact mul_le_mul' h1 (iInf_le _ i)
  have hkk := le_iInf hstep
  have h2k : (2 : ℕ∞) ≤ ⨅ i, (B.A.act 0 i).order := le_iInf hord
  have htop : (⨅ i, (B.A.act 0 i).order) = ⊤ := by
    by_contra hne
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← hn] at hkk h2k
    have h2n : 2 ≤ n := by exact_mod_cast h2k
    have hnn : n * n ≤ n := by exact_mod_cast hkk
    nlinarith
  funext i
  have hi : (B.A.act 0 i).order = ⊤ := by
    apply eq_top_iff.mpr
    rw [← htop]
    exact iInf_le _ i
  exact MvPowerSeries.order_eq_top_iff.mp hi
end PositivityTheory.HtPt.Ca
