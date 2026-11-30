-- Prove2me | solution 1 for PI.OrbBoundFW.orbit_place_term_le_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:39:52.799912+00:00
-- url     : https://prove2.me/submissions/52f18d1b-718d-42b0-8624-c7019f12088b

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_63.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_SummableTruncatedGeometric
import Theorems.hex_14.hex_be.Thm_PI_OrbBoundFW_orbit_map_add_natCast
import Theorems.hex_67.hex_62.Thm_PI_OrbBoundFW_sum_tops_on_orbit
import Theorems.hex_ee.hex_3a.Thm_PI_OrbBoundFW_tsum_le_tsum_of_nonneg_le
import Theorems.hex_f4.hex_a7.Thm_PI_OrbBoundFW_orbit_local_term_nonneg
import Theorems.hex_3e.hex_1a.Thm_PI_OrbBoundFW_mem_top_orbit_set_iff
import Theorems.hex_26.hex_8c.Thm_PI_OrbBoundFW_orbit_local_capacity_eq
import Theorems.hex_12.hex_80.Thm_PI_OrbBoundFW_summable_truncated_geometric
import Theorems.hex_04.hex_84.Thm_Formalism_BasicNotions_positionPlace_conjugate_partner
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces
open PI PI.OrbBoundFW
variable {D : D7} {L : SizeData₂ D}
namespace PI.OrbBoundFW
theorem _root_.solution {X : Inst D L} {E : Ent D} (hS : Shape D L X E) (K : Consts) (hK1 : 0 ≤ K.dl1)
    (hK2 : 0 ≤ K.dl2) {p : ℕ} [Fact p.Prime] (h : OrbOK D p) (u : D.what₂.Word) {i : ℕ} (hi : i < D.R.m)
    {r : Pl D} (hr : r ∈ repsPl X p) (hk : r ∈ kindBC D p)
    (Th : MvPowerSeries (ZMod (nP D p) × Fin (D.R.N i) × Fin (D.R.N (i + 1))) ℂ_[p]) :
    g0Pl X K p (i + 1) r ≤ ∑ s ∈ (orbLoc E p h u i r Th).TT, (orbLoc E p h u i r Th).baseTerm s := by
  have hnn : 0 ≤ ∑ s ∈ (orbLoc E p h u i r Th).TT, (orbLoc E p h u i r Th).baseTerm s :=
    Finset.sum_nonneg fun s _ => orbit_local_term_nonneg _ s
  unfold g0Pl
  split_ifs with hr1
  swap
  · exact hnn
  refine max_le ?_ hnn
  have hsg : IsSg D p := by
    rcases (Finset.mem_filter.1 hk).2 with h1 | h1
    · exact h1
    · rw [hr1] at h1; exact absurd h1 (by decide)
  obtain ⟨t0, ht0, rfl⟩ : ∃ t0 ∈ reps X p, r = (false, t0) := by
    unfold repsPl at hr
    rw [if_pos hsg] at hr
    obtain ⟨t0, ht0, e⟩ := Finset.mem_image.1 hr
    exact ⟨t0, ht0, e.symm⟩
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) h.five)
  have ha : 1 < L.sc.a := hS.xa.2
  have hlog : 0 ≤ Real.logb p (2 * L.sc.a) := Real.logb_nonneg hp1 (by linarith)
  have hdl : 0 ≤ dl X K p t0 := by
    unfold dl
    exact add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg hK1 (Nat.cast_nonneg _)) (sq_nonneg _)) hlog)
      (mul_nonneg (mul_nonneg hK2 (Nat.cast_nonneg _)) (sq_nonneg _))
  unfold g0
  refine (sub_le_self _ hdl).trans ?_
  rw [sum_tops_on_orbit X hsg ht0 (orbLoc E p h u i (false, t0) Th).TT (mem_top_orbit_set_iff E p h u i (false, t0) Th)]
  refine Finset.sum_le_sum fun s hs => ?_
  have hs' : IsTopPl D (orbMap D p (false, t0) s) := (mem_top_orbit_set_iff E p h u i (false, t0) Th s).1 hs
  set t := (orbMap D p (false, t0) s).2 with ht
  have hom : orbMap D p (false, t0) s = (false, t) := Prod.ext hs'.1 rfl
  have htT : t ∈ D.host.TT := hs'.2
  have hpart : ∀ e : ℕ, orbMap D p (false, t0) (s + (e : ZMod (nP D p))) = partner D p t e := by
    intro e; rw [orbit_map_add_natCast, hom, positionPlace_conjugate_partner]
  have hpart1 : ∀ e, Odd e → (partner D p t e).1 = true := by
    intro e he
    show decide (IsSg D p ∧ Odd e) = true
    exact decide_eq_true ⟨hsg, he⟩
  have hExcl : ∀ e, Odd e → ¬ Excl D p t e := by
    rintro e he ⟨_, s', _, _, hd⟩
    have h2 := congrArg Prod.fst hd.2.1
    rw [hpart1 e he] at h2
    exact Bool.noConfusion h2
  have hdTop : (orbLoc E p h u i (false, t0) Th).dTop s = ⊤ := by
    unfold Formalism.MainNotions.product_zeroth_first_parts.Loc.dTop
    refine top_unique (le_iInf₂ fun e he => ?_)
    exfalso
    have hT0 := (mem_top_orbit_set_iff E p h u i (false, t0) Th _).1 he.2
    have hT : IsTopPl D (partner D p t e) := by rw [← hpart e]; exact hT0
    have h2 := hT.1
    rw [hpart1 e he.1] at h2
    exact Bool.noConfusion h2
  unfold Formalism.MainNotions.product_zeroth_first_parts.Loc.baseTerm
  rw [hdTop]
  have hl : ((orbLoc E p h u i (false, t0) Th).l : ℝ) = (p : ℝ) := rfl
  apply tsum_le_tsum_of_nonneg_le
  · intro e
    split_ifs
    · exact le_max_left _ _
    · exact le_refl 0
  · intro e
    by_cases he : Odd e
    · have hne : (e : ℕ∞) ≠ ⊤ := ENat.natCast_ne_top e
      rw [if_pos ⟨he, hExcl e he⟩, if_pos ⟨he, hne⟩, max_comm]
      refine max_le_max ?_ le_rfl
      have hal := hS.alG u i hi t htT
      have hcap := hS.capG u i hi (orbMap D p (false, t0) (s + (e : ZMod (nP D p))))
      rw [← orbit_local_capacity_eq E p h u i (false, t0) Th, hpart] at hcap
      have hpe : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (by linarith) e
      have hrow : ((((orbLoc E p h u i (false, t0) Th).nu s).rowLen 0 : ℕ) : ℝ) -
          ((((orbLoc E p h u i (false, t0) Th).nu s).rowLen 1 : ℕ) : ℝ) =
          E.row u i (false, t) 0 - E.row u i (false, t) 1 := by
        rw [← hom]; rfl
      rw [hl, hrow]
      unfold capU
      exact sub_le_sub (div_le_div_of_nonneg_right hal hpe.le) hcap
    · rw [if_neg (fun h' => he h'.1), if_neg (fun h' => he h'.1)]
  · exact summable_truncated_geometric _ _ (by rw [hl]; exact hp1) _ (fun e => Nat.cast_nonneg _) _
end PI.OrbBoundFW
