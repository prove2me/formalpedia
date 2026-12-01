-- Prove2me | solution 1 for WiesemannRMDP.SRect.prop_3_1_c
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T19:24:48.618502+00:00
-- url     : https://prove2.me/submissions/834ecb4e-6026-43ae-8c5e-2301257d82c6

import Definitions.hex_4e.hex_9b.Def_FoundationsML_ReinforcementLearning_InducedReward
import Definitions.hex_81.hex_15.Def_FoundationsML_ReinforcementLearning_InducedTransition
import Definitions.hex_17.hex_46.Def_FoundationsML_ReinforcementLearning_IsPolicy
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_fd.hex_8b.Def_WiesemannRMDP_SRect_Model
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import Theorems.hex_af.hex_22.Thm_WiesemannRMDP_SRect_prop_3_1_b

namespace WiesemannRMDP.SRect

open FoundationsML.ReinforcementLearning Matrix

/-- Proposition 3.1 (c) (Wiesemann, Kuhn & Rustem, *Robust Markov Decision Processes*,
Optimization Online 2610, revision of February 9, 2012, p. 15): for given `π ∈ Π` and `ξ ∈ Ξ`,
if `w ∈ ℝ^S` satisfies `w ≤ r̂(π; ξ) + λ P̂(π; ξ) w`, then `w ≤ v(π; ξ)`.

**Formalization Note.** Both inequalities are componentwise on `ℝ^S`. `v` is the series (8). -/
theorem _root_.solution {St Act : Type*} [Fintype St] [DecidableEq St] [Fintype Act]
    [Nonempty St] [Nonempty Act] {q L : ℕ} (M : Model St Act q L) (hM : M.Standing)
    (π : St → Act → ℝ) (hπ : IsPolicy π) (ξ : Fin q → ℝ) (hξ : ξ ∈ M.Xi) (w : St → ℝ)
    (hw : w ≤ M.rhat π ξ + M.lam • (M.Phat π ξ *ᵥ w)) :
    w ≤ M.v π ξ := by
  classical
  let P := M.Phat π ξ
  let v := M.v π ξ
  have hv : v = M.rhat π ξ + M.lam • (P *ᵥ v) :=
    (WiesemannRMDP.SRect.prop_3_1_b M hM π hπ ξ hξ v).2 rfl
  have hprob := hM.2.2.2.1 ξ hξ
  have hdiscount := hM.2.2.2.2.2.1
  have hp (s t : St) : 0 ≤ P s t := Finset.sum_nonneg fun a _ =>
    mul_nonneg ((hπ s).1 a) ((hprob s a).1 t)
  have hs (s : St) : ∑ t, P s t = 1 := by
    change ∑ t, ∑ a, π s a * M.pXi ξ s a t = 1
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,(fun a => (hprob s a).2),mul_one]
    exact (hπ s).2
  obtain ⟨j,hj,hmax⟩ := Finset.univ.exists_max_image (fun s => w s - v s) Finset.univ_nonempty
  have hdiff : w j - v j ≤ M.lam * (w j - v j) := by
    have hu := hw j
    have hvj := congrFun hv j
    change w j ≤ M.rhat π ξ j + M.lam * (P *ᵥ w) j at hu
    change v j = M.rhat π ξ j + M.lam * (P *ᵥ v) j at hvj
    have hsum : (P *ᵥ (w - v)) j ≤ w j - v j := by
      change ∑ t, P j t * (w t - v t) ≤ _
      calc
        _ ≤ ∑ t, P j t * (w j - v j) :=
          Finset.sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (hmax t ht) (hp j t))
        _ = _ := by rw [← Finset.sum_mul,hs,one_mul]
    rw [Matrix.mulVec_sub,Pi.sub_apply] at hsum
    have hh := mul_le_mul_of_nonneg_left hsum hdiscount.1.le
    linarith only [hu,hvj,hh]
  have hnon : w j - v j ≤ 0 := by
    by_contra! h
    have h' := mul_lt_mul_of_pos_right hdiscount.2 h
    linarith
  intro s
  exact sub_nonpos.mp ((hmax s (Finset.mem_univ _)).trans hnon)


end WiesemannRMDP.SRect
