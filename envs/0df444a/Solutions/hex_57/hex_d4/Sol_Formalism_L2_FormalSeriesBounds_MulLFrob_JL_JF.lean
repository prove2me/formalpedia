-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.MulLFrob.JL_JF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:58:53.926067+00:00
-- url     : https://prove2.me/submissions/7c3e11d3-eecd-463f-bb93-d812bc58e2ca

import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Theorems.hex_42.hex_e0.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_pderiv_eval_single
import Theorems.hex_7d.hex_09.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_germEval_oneStandardPoint_self
import Theorems.hex_0b.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_ev_zero_pt
import Theorems.hex_06.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_pderiv_pt
import Theorems.hex_f1.hex_d5.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_constant_zero_first_then_zero
import Theorems.hex_bf.hex_0d.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_formalGroupLaw_ev_x_zero
import Theorems.hex_61.hex_dc.Thm_Formalism_L2_FormalSeriesBounds_Agr_symm
import Theorems.hex_1e.hex_f9.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_X
import Theorems.hex_0f.hex_34.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_ev
import Theorems.hex_69.hex_19.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_mul
import Theorems.hex_13.hex_7f.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_sum
import Theorems.hex_56.hex_26.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_eval_points_two
import Theorems.hex_fc.hex_84.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_1
import Theorems.hex_55.hex_91.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pt
import Theorems.hex_fa.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_Van_const
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_56.hex_5b.Thm_Formalism_L2_FormalSeriesBounds_eval_points_two
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_d0.hex_14.Thm_ReciprocityTheory_PGsh_Up_MulStable_const
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.MulLFrob
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.MulLFrob
theorem _root_.solution {V : VF C} {O : Type} [CommRing O] [StarRing O] (Y : FBChart C V O dd) :
    Jac Y.lg * JF Y.B.G = 1 := by
  funext k i
  have hAdd : addOf Y.B.G.F (pt C (n := 2) dd 0) (pt C dd 1) = Y.B.G.F :=
    funext fun j => PartialDerivEval.eval_points_two _
  have h1 := Y.lg_add k
  rw [hAdd] at h1
  have h2 := congrArg (pderiv C ((1 : Fin 2), i)) h1
  have hd0 : ∀ g : PS C 1 dd, pderiv C ((1 : Fin 2), i) (ev (n := 2) ![pt C dd 0] g) = 0 := by
    intro g
    rw [pderiv_eval_single (P := pt C (n := 2) dd 0) (fun j => z0_pt 0 j)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [pderiv_pt, if_neg (fun h => absurd (Prod.mk.inj h).1 (by decide)), mul_zero]
  have hd1 : ∀ g : PS C 1 dd, pderiv C ((1 : Fin 2), i) (ev (n := 2) ![pt C dd 1] g) =
      ev (n := 2) ![pt C dd 1] (pderiv C ((0 : Fin 1), i) g) := by
    intro g
    rw [pderiv_eval_single (P := pt C (n := 2) dd 1) (fun j => z0_pt 1 j),
      Finset.sum_eq_single i (fun j _ hj => by rw [pderiv_pt, if_neg (fun h => hj (Prod.mk.inj h).2), mul_zero])
        (fun h => absurd (Finset.mem_univ i) h), pderiv_pt, if_pos rfl, mul_one]
  rw [map_add, pderiv_eval_single (P := Y.B.G.F) Y.B.G.const, hd0, hd1, zero_add] at h2
  have h3 := congrArg (ev (n := 1) ![pt C dd 0, 0]) h2
  rw [ev_sum constant_zero_first_then_zero] at h3
  have hL : ∀ j, ev (n := 1) ![pt C dd 0, 0] (ev ![Y.B.G.F] (pderiv C ((0 : Fin 1), j) (Y.lg k))) =
      pderiv C ((0 : Fin 1), j) (Y.lg k) := by
    intro j
    rw [ev_ev (z0_1 _ Y.B.G.const) constant_zero_first_then_zero]
    have e : (fun k' j' => ev (n := 1) ![pt C dd 0, 0] ((![Y.B.G.F] : Fin 1 → Pt C 2 dd) k' j')) =
        ![pt C dd 0] := by
      funext k' j'
      fin_cases k'
      exact formalGroupLaw_ev_x_zero Y.B.G j'
    rw [e, germEval_oneStandardPoint_self]
  have hR : ∀ g : PS C 1 dd, ev (n := 1) ![pt C dd 0, 0] (ev ![pt C (n := 2) dd 1] g) =
      MvPowerSeries.C (constantCoeff g) := by
    intro g
    rw [ev_ev (z0_1 (pt C (n := 2) dd 1) (fun j => z0_pt 1 j)) constant_zero_first_then_zero]
    have e : (fun k' j' => ev (n := 1) ![pt C dd 0, 0]
        ((![pt C (n := 2) dd 1] : Fin 1 → Pt C 2 dd) k' j')) = ![(0 : Pt C 1 dd)] := by
      funext k' j'; fin_cases k'; exact ev_X constant_zero_first_then_zero 1 j'
    rw [e, ev_zero_pt]
  simp only [ev_mul constant_zero_first_then_zero, hL] at h3
  rw [hR] at h3
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Jac, JF]
  rw [h3]
  have hc : constantCoeff (pderiv C ((0 : Fin 1), i) (Y.lg k)) = if k = i then 1 else 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add,
      Y.lg_lin k _ (by simp), coeff_X]
    by_cases hki : k = i
    · subst hki; simp
    · rw [if_neg hki, if_neg (fun h => hki (by
        have := (Finsupp.single_left_inj one_ne_zero).1 h
        exact (Prod.mk.inj this).2.symm)), zero_mul]
  rw [hc]
  split_ifs <;> simp
end Formalism.L2.FormalSeriesBounds.MulLFrob
