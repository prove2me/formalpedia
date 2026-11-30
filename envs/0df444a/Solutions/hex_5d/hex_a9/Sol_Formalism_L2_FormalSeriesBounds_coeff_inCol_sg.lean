-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.coeff_inCol_sg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:22:51.10322+00:00
-- url     : https://prove2.me/submissions/1cb7deef-0246-4999-9ca6-638e7528130d

import Definitions.hex_f6.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCartSelfSt
import Definitions.hex_ad.hex_03.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieGermI
import Definitions.hex_67.hex_5a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAddCvSelf
import Theorems.hex_d5.hex_b6.Thm_Formalism_L2_FormalSeriesBounds_coeff_rename_zero
import Theorems.hex_c4.hex_1e.Thm_Formalism_L2_FormalSeriesBounds_hCol_inj
import Theorems.hex_51.hex_7d.Thm_Formalism_L2_FormalSeriesBounds_coeff_subst_rename_inj
import Theorems.hex_46.hex_50.Thm_Formalism_L2_FormalSeriesBounds_col_inj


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
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C]
variable [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} (Y : FBChart C V O dd)
variable {d : ℕ} {I0 : Type} [Fintype I0] (p : SelfData Y d I0)
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (c : Fin 2) (v : Fin 2 × Fin dd → C) (μ : Fin 2 × Fin dd →₀ ℕ) :
    coeff μ (inCol c (Y.rawCol.sg fun i => v (c, i))) =
      -∑ x, v x * coeff (μ.mapDomain (fun x => ((0 : Fin 2), x)) + Finsupp.single ((1 : Fin 2), x) 1) (hCol c Y.h) := by
  unfold inCol hCol
  by_cases hr : ∀ x, μ x ≠ 0 → x.1 = c
  · have hμ : (μ.mapDomain Prod.snd).mapDomain (fun x : Fin dd => (c, x)) = μ := by
      rw [← Finsupp.mapDomain_comp]
      conv_rhs => rw [← Finsupp.mapDomain_id (v := μ)]
      apply Finsupp.mapDomain_congr
      intro x hx
      exact Prod.ext (hr x (Finsupp.mem_support_iff.1 hx)).symm rfl
    rw [← hμ, coeff_subst_rename_inj _ (col_inj c)]
    show -∑ i, v (c, i) * MvPowerSeries.coeff
      ((μ.mapDomain Prod.snd).mapDomain (fun x : Fin dd => ((0 : Fin 2), x)) + Finsupp.single ((1 : Fin 2), i) 1) Y.h = _
    rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have hE : ((μ.mapDomain Prod.snd).mapDomain (fun x : Fin dd => (c, x))).mapDomain (fun x => ((0 : Fin 2), x)) +
          Finsupp.single ((1 : Fin 2), (c, i)) 1 =
          ((μ.mapDomain Prod.snd).mapDomain (fun x : Fin dd => ((0 : Fin 2), x)) +
            Finsupp.single ((1 : Fin 2), i) 1).mapDomain (fun q : Fin 2 × Fin dd => (q.1, (c, q.2))) := by
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
        simp only [← Finsupp.mapDomain_comp]
        rfl
      rw [hE, coeff_subst_rename_inj _ (hCol_inj c)]
    · intro c' _ hc'
      apply Finset.sum_eq_zero
      intro i _
      rw [coeff_rename_zero (fun q : Fin 2 × Fin dd => (q.1, (c, q.2))) _ _ ((1 : Fin 2), (c', i)) (by simp), mul_zero]
      intro q hq
      simp only [Prod.mk.injEq] at hq
      exact hc' hq.2.1.symm
    · intro h
      exact absurd (Finset.mem_univ c) h
  · push_neg at hr
    obtain ⟨x0, hx0, hx0c⟩ := hr
    rw [coeff_rename_zero (fun x : Fin dd => (c, x)) _ μ x0 hx0 (fun a ha => hx0c (by rw [← ha]))]
    symm
    rw [neg_eq_zero]
    apply Finset.sum_eq_zero
    intro x _
    have hne : (μ.mapDomain (fun x => ((0 : Fin 2), x)) + Finsupp.single ((1 : Fin 2), x) 1 : Fin 2 × (Fin 2 × Fin dd) →₀ ℕ)
        ((0 : Fin 2), x0) ≠ 0 := by
      rw [Finsupp.add_apply, Finsupp.mapDomain_apply (fun a b h => (Prod.ext_iff.1 h).2), Finsupp.single_apply,
        if_neg (by simp)]
      simpa using hx0
    rw [coeff_rename_zero (fun q : Fin 2 × Fin dd => (q.1, (c, q.2))) _ _ ((0 : Fin 2), x0) hne, mul_zero]
    intro q hq
    simp only [Prod.mk.injEq] at hq
    exact hx0c (by rw [← hq.2])
end Formalism.L2.FormalSeriesBounds
