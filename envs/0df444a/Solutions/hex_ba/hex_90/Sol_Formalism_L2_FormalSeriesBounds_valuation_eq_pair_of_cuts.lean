-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.valuation_eq_pair_of_cuts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:59:40.376429+00:00
-- url     : https://prove2.me/submissions/262cdf24-4eb1-4893-b4f8-4bb64a9bc2d2

import Definitions.hex_12.hex_60.Def_Formalism_LocalToGlobal_CharacterGerms_IntSProd
import Definitions.hex_4e.hex_57.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationEqPairOfLogUnitGerm
import Theorems.hex_f6.hex_b3.Thm_Formalism_L2_FormalSeriesBounds_VP_expS_copies
import Theorems.hex_06.hex_ec.Thm_Formalism_L2_FormalSeriesBounds_VP_rowCopy_mul_exp
import Theorems.hex_d3.hex_e8.Thm_Formalism_BaseCaseIdentities_HasWtG_mul
import Theorems.hex_48.hex_3f.Thm_Formalism_BaseCaseIdentities_HasWt_mul
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_bb.hex_13.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mul
import Theorems.hex_bb.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mvExp
import Theorems.hex_15.hex_6f.Thm_Formalism_L2_FormalSeriesBounds_EqOn_rename
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul
import Theorems.hex_ab.hex_eb.Thm_Formalism_L2_FormalSeriesBounds_VP_IntS_X
import Theorems.hex_2c.hex_ea.Thm_Formalism_L2_FormalSeriesBounds_VP_IntS_prod
import Theorems.hex_e3.hex_84.Thm_Formalism_L2_FormalSeriesBounds_VP_hs
import Theorems.hex_f3.hex_a4.Thm_Formalism_L2_FormalSeriesBounds_VP_intInv
import Theorems.hex_29.hex_d8.Thm_Formalism_L2_FormalSeriesBounds_VP_jet_orb
import Theorems.hex_c4.hex_c5.Thm_Formalism_L2_FormalSeriesBounds_VP_pullN_ev
import Theorems.hex_66.hex_a9.Thm_Formalism_L2_FormalSeriesBounds_VP_pullN_mul
import Theorems.hex_48.hex_4a.Thm_Formalism_L2_FormalSeriesBounds_VP_pullN_prod
import Theorems.hex_73.hex_81.Thm_Formalism_L2_FormalSeriesBounds_VP_pullback_one_var_mul
import Theorems.hex_d4.hex_96.Thm_Formalism_L2_FormalSeriesBounds_VP_pullback_one_var_one
import Theorems.hex_d0.hex_7d.Thm_Formalism_L2_FormalSeriesBounds_VP_pullback_one_var_prod
import Theorems.hex_f9.hex_d2.Thm_Formalism_L2_FormalSeriesBounds_VP_rowOf_mul
import Theorems.hex_15.hex_4b.Thm_Formalism_L2_FormalSeriesBounds_VP_rowOf_prod
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_FormalSeriesBounds_VP_rowOf_toAllS
import Theorems.hex_c3.hex_90.Thm_Formalism_L2_FormalSeriesBounds_VP_toAllS_mul
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst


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
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution : ValEqPFromCutsSt := by
  intro C _ _ V O _ _ dd d _ Orb _ I _ Y p H Ls n h1 h2 h3 h4 hs P hP Po hQ kind hk S t ht gr hg
  obtain ⟨U, hUi, hU0, hUeq⟩ := h2 hs
  obtain ⟨U', hU'i, hU'U⟩ := VP.intInv hUi hU0
  choose G hGi hGe using fun o ρ => h3 hs o (S o) (t o) (ht o) (gr o ρ) (hg o ρ)
  have hpt : ∀ b : Fin n, ∀ s : Fin 1 × Fin dd, MvPowerSeries.constantCoeff (![pt C dd b] s.1 s.2) = 0 := by
    intro b s
    simp [pt]
  have hpti : ∀ b : Fin n, ∀ s : Fin 1 × Fin dd, IntS V (![pt C dd b] s.1 s.2) := by
    intro b s
    simp only [Matrix.cons_val_fin_one, pt]
    exact VP.IntS_X _
  have hb : ∀ b : Fin n, pull1 Y p (U' * ∏ o, G o b) * pull1 Y p (FB.expS C ((Y.k : C) • Y.B.hL C Y.h Y.w0)) =
      ∏ o, toAllS o (gr o b * mvExp (Y.raw (p o)).hRow) := by
    intro b
    have e1 : pull1 Y p U' * pull1 Y p U = 1 := by rw [← VP.pullback_one_var_mul, hU'U, VP.pullback_one_var_one]
    rw [hUeq, VP.pullback_one_var_mul, VP.pullback_one_var_prod]
    simp only [hGe, VP.toAllS_mul]
    rw [Finset.prod_mul_distrib]
    calc pull1 Y p U' * (∏ o, toAllS o (gr o b)) * (pull1 Y p U * ∏ o, toAllS o (mvExp (Y.raw (p o)).hRow))
        = (pull1 Y p U' * pull1 Y p U) * ((∏ o, toAllS o (gr o b)) * ∏ o, toAllS o (mvExp (Y.raw (p o)).hRow)) := by
          ring
      _ = _ := by rw [e1, one_mul]
  have hpull : pullN Y p ((∏ b : Fin n, ev (n := n) ![pt C dd b] (U' * ∏ o, G o b)) *
      ∏ b : Fin n, ev (n := n) ![pt C dd b] (FB.expS C ((Y.k : C) • Y.B.hL C Y.h Y.w0))) =
      ∏ o, MvPowerSeries.rename (VP.eAll n o)
        (∏ ρ : Fin n, (rowCopy ρ (gr o ρ) * mvExp (rowCopy ρ (Y.raw (p o)).hRow))) := by
    rw [VP.pullN_mul, VP.pullN_prod, VP.pullN_prod, ← Finset.prod_mul_distrib]
    simp only [VP.pullN_ev, ← VP.rowOf_mul, hb, VP.rowOf_prod, VP.rowOf_toAllS, VP.rowCopy_mul_exp, map_prod]
    exact Finset.prod_comm
  refine ⟨∏ b : Fin n, ev (n := n) ![pt C dd b] (U' * ∏ o, G o b), ?_, ?_⟩
  · exact VP.IntS_prod _ fun b _ =>
      IntS.subst (hpt b) (hpti b) (IntS.mul hU'i (VP.IntS_prod _ fun o _ => hGi o b))
  · unfold FBChart.nab nabValN
    rw [h1 n (Ls.ι n) (Ls.cp n) (Ls.uv n) P _ hQ, VP.expS_copies Y n, hpull, VP.jet_orb]
    exact Finset.prod_congr rfl fun o _ =>
      h4 C V d (I o) (Fin dd) (Y.raw (p o)) (H o) n (Po o) (kind o) (hk o) (gr o)
end Formalism.L2.FormalSeriesBounds
