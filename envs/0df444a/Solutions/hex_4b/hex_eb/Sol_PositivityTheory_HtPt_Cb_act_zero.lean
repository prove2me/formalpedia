-- Prove2me | solution 1 for PositivityTheory.HtPt.Cb.act_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:29:30.988777+00:00
-- url     : https://prove2.me/submissions/e9c6da09-6481-483a-8f72-0ce9c5be7050

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_cb.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogClosed
import Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase
import Theorems.hex_15.hex_6d.Thm_PositivityTheory_HtPt_Cb_mul_act
import Theorems.hex_44.hex_ed.Thm_PositivityTheory_HtPt_Cb_lin_act_zero
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cb
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
variable {R : Type} [CommRing R] {d : ℕ} {l m n : ℕ}
variable {G : FGLaw R d} {O : Type} [CommRing O] (A : OAct O G)
namespace PositivityTheory.HtPt.Cb
theorem _root_.solution : A.act 0 = 0 := by
  have h2 : ∀ i, (2 : ℕ) ≤ (A.act 0 i).order := fun i => nat_le_order fun e he => by
    have : e.degree = 0 ∨ e.degree = 1 := by omega
    rcases this with h | h
    · rw [Finsupp.degree_eq_zero_iff] at h
      rw [h, coeff_zero_eq_constantCoeff_apply, A.const]
    · obtain ⟨⟨s, c⟩, rfl⟩ : ∃ s, e = Finsupp.single s 1 := by
        have := (Finsupp.sum_eq_one_iff e).1 (by exact h)
        exact this
      obtain rfl : s = 0 := Subsingleton.elim _ _
      exact congrFun (congrFun (lin_act_zero A) i) c
  funext i
  have h : A.act 0 i = ev ![A.act 0] (A.act 0 i) := by
    have := A.mul_act 0 0
    rw [mul_zero] at this
    exact congrFun this i
  have h3 := le_order_subst (LogPf.CZ.hasSubst (show ZZ ![A.act 0] by (repeat' with_reducible first | assumption | exact Z_pt _ | exact Z_zero | exact Z_act _ _ | exact ZZ_nil | exact Z_ptPow _ _ | apply Z_add | apply Z_comp1 | apply ZZ_cons | apply Z_ep))) (A.act 0 i)
  change _ ≤ (ev ![A.act 0] (A.act 0 i)).order at h3
  rw [← h] at h3
  have h4 : ((2 : ℕ) : ℕ∞) ≤ ⨅ s : Fin 1 × Fin d, ((![A.act 0] : Fin 1 → Pt R 1 d) s.1 s.2).order :=
    le_iInf fun ⟨s, c⟩ => by fin_cases s; exact h2 c
  have h5 := (mul_le_mul_left h4 _).trans h3
  have h6 := h2 i
  rw [Pi.zero_apply, ← order_eq_top_iff]
  by_contra hne
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 hne
  rw [← hN] at h5 h6
  norm_cast at h5 h6
  omega
end PositivityTheory.HtPt.Cb
