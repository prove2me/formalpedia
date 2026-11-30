-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_coef_d__29605fbc2b5a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:29:57.402687+00:00
-- url     : https://prove2.me/submissions/a315b690-c5af-4afd-b5a5-3e1b4c68fa32

import Definitions.hex_de.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AlgebraMapInvFf
import Definitions.hex_f4.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DSymmHypsInhabited
import Definitions.hex_7f.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_IsInLieAlgebraISmulAddConjTranspose
import Definitions.hex_9e.hex_b1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdPhysApplySingle
import Theorems.hex_16.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_sum_plus_kk
import Theorems.hex_51.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_sum_minus_kk
import Theorems.hex_34.hex_c5.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_conj_single_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Kset ε) (c d : Fin n) (x : Fin n × Fin n) :
    ∑ i ∈ plusIdx ε, ∑ a ∈ minusIdx ε, (k * Matrix.single i a (1 : ℂ) * kᴴ : Matrix (Fin n) (Fin n) ℂ) c d * star (adMat ε k x (i, a)) =
      if x = (c, d) ∧ ε c = true ∧ ε d = false then 1 else 0 := by
  by_cases hx : IsPhys ε x
  · obtain ⟨j, b⟩ := x
    have hj : ε j = true := hx.1
    have hb : ε b = false := hx.2
    have hterm : ∀ i ∈ plusIdx ε, ∀ a ∈ minusIdx ε,
        (k * Matrix.single i a (1 : ℂ) * kᴴ : Matrix (Fin n) (Fin n) ℂ) c d * star (adMat ε k (j, b) (i, a)) =
          (k c i * star (k j i)) * (k b a * star (k d a)) := by
      intro i hi a ha
      have hia : IsPhys ε (i, a) := ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp ha).2⟩
      rw [conj_single_apply]
      simp only [adMat, hx, hia, if_true, star_mul', star_star]
      ring
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun a ha => hterm i hi a ha,
      ← Finset.sum_mul_sum, sum_plus_kk hk c j (Or.inr hj), sum_minus_kk hk b d (Or.inl hb)]
    rcases eq_or_ne c j with h1 | h1 <;> rcases eq_or_ne b d with h2 | h2
    · subst h1
      subst h2
      simp [hj, hb]
    · rw [if_neg h2, mul_zero, if_neg]
      rintro ⟨h, -⟩
      exact h2 (Prod.ext_iff.mp h).2
    · rw [if_neg h1, zero_mul, if_neg]
      rintro ⟨h, -⟩
      exact h1 (Prod.ext_iff.mp h).1.symm
    · rw [if_neg h1, zero_mul, if_neg]
      rintro ⟨h, -⟩
      exact h1 (Prod.ext_iff.mp h).1.symm
  · rw [if_neg]
    · refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun a ha => ?_
      have hia : IsPhys ε (i, a) := ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp ha).2⟩
      have hne : x ≠ (i, a) := fun h => hx (h ▸ hia)
      simp [adMat, hx, hne]
    · rintro ⟨rfl, h1, h2⟩
      exact hx ⟨h1, h2⟩
end ReciprocityTheory.ChartRestriction.DS.TRGap
