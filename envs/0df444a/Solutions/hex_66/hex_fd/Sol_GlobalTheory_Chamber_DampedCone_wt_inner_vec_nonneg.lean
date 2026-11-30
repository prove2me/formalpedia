-- Prove2me | solution 1 for GlobalTheory.Chamber.DampedCone.wt_inner_vec_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:19:11.454242+00:00
-- url     : https://prove2.me/submissions/06f1baff-846f-4801-819d-88351b76c163

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula
import Theorems.hex_59.hex_1d.Thm_GlobalTheory_Chamber_DampedCone_vec_mem
import Theorems.hex_b3.hex_da.Thm_GlobalTheory_Chamber_DampedCone_mem_orth
import Theorems.hex_5c.hex_ae.Thm_GlobalTheory_Chamber_DampedCone_inner_vec_of_below

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.DampedCone
variable {k : ℕ}
namespace GlobalTheory.Chamber.DampedCone
theorem _root_.solution {P Q : Finset (SV k)} (h : IsPar P) (e : Q ⊆ P) {u v : SV k} (hu : u ∈ P) (hv : v ∈ P) :
    0 ≤ ⟪wt Q u, vec v⟫_ℝ := by
  classical
  let n : SV k → ℝ := fun a => ⟪vec a, vec a⟫_ℝ
  have v0 : vec (0 : SV k) = 0 := by ext i; simp [vec]
  have n0 : ∀ a, n 0 ≤ n a := fun a => (inner_vec_of_below fun i hi => (hi rfl).elim).2
  have hmin : ∀ a ∈ insert 0 P, ∀ b ∈ P, ⟪vec a, vec b⟫_ℝ = min (n a) (n b) := fun a ha b hb => by
    have : Below a b ∨ Below b a := (mem_insert.1 ha).elim (fun e => .inl fun i hi => (hi (e ▸ rfl)).elim)
      fun ha => h.2 a ha b hb
    rcases this with e | e
    · rw [(inner_vec_of_below e).1, min_eq_left (inner_vec_of_below e).2]
    · rw [real_inner_comm, (inner_vec_of_below e).1, min_eq_right (inner_vec_of_below e).2]
  have hy : ∀ y ∈ aP Q, (∀ q ∈ Q, ⟪vec u - y, vec q⟫_ℝ = 0) → wt Q u = vec u - y := fun y hy h0 => by
    rw [wt, show pr Q (vec u) = y from Submodule.eq_starProjection_of_mem_orthogonal hy (mem_orth h0)]
  obtain ⟨a, ha, hA⟩ := exists_max_image ((insert 0 Q).filter (n · ≤ n u)) n ⟨0, by simp [n0]⟩
  obtain ⟨ha, hau⟩ := mem_filter.1 ha
  have ha' : vec a ∈ aP Q := (mem_insert.1 ha).elim (fun e => by rw [e, v0]; exact zero_mem _) vec_mem
  have haP := insert_subset_insert _ e ha
  have hA' : ∀ q ∈ Q, n q ≤ n u → n q ≤ n a := fun q hq hh => hA q (mem_filter.2 ⟨mem_insert_of_mem hq, hh⟩)
  have hu' := mem_insert_of_mem (b := 0) hu
  by_cases hB : (Q.filter (n u < n ·)).Nonempty
  · obtain ⟨b, hb, hB⟩ := exists_min_image _ n hB
    obtain ⟨hb, hub⟩ := mem_filter.1 hb
    have hD : 0 < n b - n a := by linarith
    have hc : ∀ w ∈ P, ⟪vec u - (((n b - n u) / (n b - n a)) • vec a + ((n u - n a) / (n b - n a)) • vec b), vec w⟫_ℝ =
        ((n b - n a) * min (n u) (n w) - (n b - n u) * min (n a) (n w) - (n u - n a) * min (n b) (n w)) / (n b - n a) :=
      fun w hw => by
        rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hmin u hu' w hw, hmin a haP w hw,
          hmin b (mem_insert_of_mem (e hb)) w hw]
        field_simp
        ring
    rw [hy _ (add_mem (Submodule.smul_mem _ _ ha') (Submodule.smul_mem _ _ (vec_mem hb))) fun q hq => ?_, hc v hv]
    · refine div_nonneg ?_ hD.le
      rcases le_total (n v) (n u) with h1 | h1
      · rw [min_eq_right h1, min_eq_right (h1.trans hub.le)]
        nlinarith [min_le_right (n a) (n v)]
      · rw [min_eq_left h1, min_eq_left (hau.trans h1)]
        nlinarith [min_le_left (n b) (n v)]
    · rw [hc q (e hq), div_eq_zero_iff]
      left
      rcases le_or_gt (n q) (n u) with h1 | h1
      · rw [min_eq_right h1, min_eq_right (h1.trans hub.le), min_eq_right (hA' q hq h1)]; ring
      · rw [min_eq_left h1.le, min_eq_left (hau.trans h1.le), min_eq_left (hB q (mem_filter.2 ⟨hq, h1⟩))]; ring
  · rw [hy _ ha' fun q hq => ?_, inner_sub_left, hmin u hu' v hv, hmin a haP v hv]
    · exact sub_nonneg.2 (min_le_min_right _ hau)
    · have h1 : n q ≤ n u := not_lt.1 fun h1 => hB ⟨q, mem_filter.2 ⟨hq, h1⟩⟩
      rw [inner_sub_left, hmin u hu' q (e hq), hmin a haP q (e hq), min_eq_right h1, min_eq_right (hA' q hq h1), sub_self]
end GlobalTheory.Chamber.DampedCone
