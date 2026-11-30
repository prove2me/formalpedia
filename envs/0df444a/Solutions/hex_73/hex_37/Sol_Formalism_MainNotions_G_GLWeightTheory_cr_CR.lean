-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.cr_CR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:04:17.960014+00:00
-- url     : https://prove2.me/submissions/27caa642-cc79-4a02-9f80-62286c8f1d92

import Definitions.hex_a5.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CasimirIsotypicNoHigherWeight
import Definitions.hex_c1.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CrLift
import Theorems.hex_7f.hex_89.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_lift
import Theorems.hex_3a.hex_87.Thm_Formalism_MainNotions_G_GLWeightTheory_casimir_acts_scalar_on_level
import Theorems.hex_20.hex_ad.Thm_Formalism_MainNotions_G_GLWeightTheory_casimir_isotypic_no_higher_weight
import Theorems.hex_7f.hex_c7.Thm_Formalism_MainNotions_G_GLWeightTheory_casimir_polynomial_isolates_level
import Theorems.hex_ef.hex_5e.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_C_comm_apply
import Theorems.hex_f5.hex_e0.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_C_stable
import Theorems.hex_04.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_C_weightSp
import Theorems.hex_7b.hex_c0.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_C_wt
import Theorems.hex_81.hex_2f.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_aeval_comm
import Theorems.hex_bc.hex_8e.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_aeval_mod
import Theorems.hex_e7.hex_db.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_aeval_stable
import Theorems.hex_fb.hex_b9.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_ht_root
import Theorems.hex_43.hex_da.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_hwv_dom
import Theorems.hex_42.hex_d6.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_quot_mk
import Theorems.hex_45.hex_27.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_quot_rel
import Theorems.hex_87.hex_1e.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_quot_top
import Theorems.hex_cd.hex_ff.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_root_mem
import Theorems.hex_56.hex_48.Thm_Formalism_MainNotions_G_GLWeightTheory_v2rep_exists_hwv
import Theorems.hex_2a.hex_69.Thm_Formalism_MainNotions_G_GLWeightTheory_v2rep_iSup_stable
import Theorems.hex_4e.hex_1d.Thm_Formalism_MainNotions_G_GLWeightTheory_v2rep_isoIn_stable
import Theorems.hex_52.hex_02.Thm_Formalism_MainNotions_G_GLWeightTheory_v2rep_shift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution [CharZero K] [FiniteDimensional K V] (E : GLOps n K V) (hR : SatisfiesGLRelations E)
    (hT : (⨆ ν, weightSp E ν) = ⊤) (W : Submodule K V) (hW : IsStableUnderOperators E W) :
    W ≤ ⨆ mu, isotypicPartIn E W mu := by
  classical
  set W2 : Submodule K V := ⨆ mu, isotypicPartIn E W mu with hW2
  have hW2st : IsStableUnderOperators E W2 := v2rep_iSup_stable E _ fun mu => v2rep_isoIn_stable E W mu
  by_contra hnot
  have hZne : W.map W2.mkQ ≠ ⊥ := by
    intro h
    apply hnot
    have := (LinearMap.le_ker_iff_map (f := W2.mkQ) (p := W)).2 h
    rwa [Submodule.ker_mkQ] at this
  have hZst : IsStableUnderOperators (cr_quot E W2 hW2st) (W.map W2.mkQ) := by
    rintro a b y ⟨x, hx, rfl⟩
    exact ⟨E a b x, hW a b x hx, rfl⟩
  have hRq := cr_quot_rel E hR W2 hW2st
  obtain ⟨mu, xb, hxbZ, hxb⟩ := v2rep_exists_hwv (cr_quot E W2 hW2st) hRq (W.map W2.mkQ) hZst
    (le_top.trans (cr_quot_top E W2 hW2st hT)) hZne
  obtain ⟨x0, hx0W, rfl⟩ := hxbZ
  obtain ⟨x, hxW, hxwt, hxq⟩ := cr_lift E hT W W2 hW hW2st mu x0 hx0W hxb.2.1
  rw [← hxq] at hxb
  have hdom : Dominant mu := cr_hwv_dom _ hRq hxb
  have hxn : x ∉ W2 := fun h => hxb.1 ((Submodule.Quotient.mk_eq_zero W2).2 h)
  have hup : ∀ a b : Fin n, a < b → E a b x ∈ W2 := by
    intro a b hab
    have := hxb.2.2 a b hab
    rw [cr_quot_mk] at this
    exact (Submodule.Quotient.mk_eq_zero W2).1 this
  set T := cr_C E with hTdef
  have hTW2 : ∀ z ∈ W2, T z ∈ W2 := cr_C_stable E W2 hW2st
  have hy : T x - ((cr_c mu : ℤ) : K) • x ∈ W2 := by
    rw [hTdef, cr_C_wt E hR mu x hxwt, add_sub_cancel_left]
    refine W2.smul_mem _ (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_)
    split_ifs with h
    · exact hW2st b a _ (hup a b h)
    · exact zero_mem _
  obtain ⟨q, hq1, hq2⟩ := casimir_polynomial_isolates_level E hR (fun _ => W) _ hy (cr_c mu)
  set x' := aeval T q x with hx'
  have h1 : x' - x ∈ W2 := by
    have := cr_aeval_mod T W2 hTW2 _ x hy q
    rwa [hq1, one_smul] at this
  have h2 : x' ∈ W := cr_aeval_stable T W (cr_C_stable E W hW) x hxW q
  have h3 : x' ∈ weightSp E mu := cr_aeval_stable T _ (cr_C_weightSp E hR mu) x hxwt q
  have h4 : x' ∉ W2 := by
    intro h
    apply hxn
    have : x = x' - (x' - x) := by abel
    rw [this]; exact W2.sub_mem h h1

  have hy0 : T x' - ((cr_c mu : ℤ) : K) • x' = aeval T q (T x - ((cr_c mu : ℤ) : K) • x) := by
    rw [map_sub, map_smul, cr_aeval_comm T T rfl q x]
  have hy0e : T (T x' - ((cr_c mu : ℤ) : K) • x') = ((cr_c mu : ℤ) : K) • (T x' - ((cr_c mu : ℤ) : K) • x') := by
    rw [hy0]
    exact casimir_acts_scalar_on_level E hR (fun _ => W) (cr_c mu) _ hq2
  have hzero : ∀ a b : Fin n, a < b → E a b x' = 0 := by
    intro a b hab
    set z := E a b x' with hz
    have hzW2 : z ∈ W2 := by
      have : z = E a b x + E a b (x' - x) := by rw [hz, ← map_add]; congr 1; abel
      rw [this]; exact W2.add_mem (hup a b hab) (hW2st a b _ h1)
    have hzwt : z ∈ weightSp E (mu + rootW a b) := v2rep_shift E hR a b mu x' h3
    set w1 := T z - ((cr_c mu : ℤ) : K) • z with hw1
    have hw1' : w1 = E a b (T x' - ((cr_c mu : ℤ) : K) • x') := by
      rw [hw1, hz, map_sub, map_smul, hTdef, cr_C_comm_apply E hR]
    have hw1e : T w1 = ((cr_c mu : ℤ) : K) • w1 := by
      rw [hw1', hTdef, cr_C_comm_apply E hR, ← hTdef, hy0e, map_smul]
    obtain ⟨r, hr1, hr2⟩ := casimir_polynomial_isolates_level E hR (fun _ => W) z hzW2 (cr_c mu)
    have hz0 : aeval T r z = 0 := by
      refine casimir_isotypic_no_higher_weight E hR (fun _ => W) mu hdom (mu + rootW a b) ?_ ?_ _ hr2
        (cr_aeval_stable T _ (cr_C_weightSp E hR _) z hzwt r)
      · rw [add_sub_cancel_left]; exact cr_root_mem a b hab
      · rw [add_sub_cancel_left]; exact cr_ht_root a b hab
    have hspan : aeval T r z - r.eval (((cr_c mu : ℤ) : K)) • z ∈ Submodule.span K {w1} := by
      refine cr_aeval_mod T (Submodule.span K {w1}) ?_ _ z (Submodule.mem_span_singleton_self w1) r
      intro y hy
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [map_smul, hw1e, smul_comm]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w1))
    rw [hz0, hr1, one_smul, zero_sub] at hspan
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hspan
    have hzt : z = (-t) • w1 := by rw [neg_smul, ht, neg_neg]
    have hw0 : w1 = 0 := by
      have : T z = ((cr_c mu : ℤ) : K) • z := by rw [hzt, map_smul, hw1e, smul_comm]
      rw [hw1, this, sub_self]
    rw [hzt, hw0, smul_zero]
  apply h4
  have hne : x' ≠ 0 := fun h => h4 (by rw [h]; exact zero_mem _)
  exact Submodule.mem_iSup_of_mem mu (Submodule.subset_span ⟨1, one_mem _, x', h2, ⟨hne, h3, hzero⟩, rfl⟩)
end Formalism.MainNotions.G.GLWeightTheory
