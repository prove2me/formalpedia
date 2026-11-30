-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.Rel.exists_eq_sum_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:28:45.683432+00:00
-- url     : https://prove2.me/submissions/a48c71dd-450b-41bf-afa9-82b81538cc9e

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_57.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_RelAlg
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Rel
namespace UpperTheory.V.UnitaryThreeInertia.Rel
theorem _root_.solution {O σ : Type} [CommRing O] [Fintype σ] (p : MvPowerSeries σ O) :
    ∃ g : σ → MvPowerSeries σ O, p = C (coeff 0 p) + ∑ i, X i * g i ∧
      ∀ i m, coeff m (g i) = 0 ∨ coeff m (g i) = coeff (Finsupp.single i 1 + m) p := by
  classical
  have hc : ∀ n : σ →₀ ℕ, n ≠ 0 → ∃ i, n i ≠ 0 := fun n hn => by
    by_contra h
    push Not at h
    exact hn (Finsupp.ext h)
  choose c hc using hc
  let q : σ → MvPowerSeries σ O := fun i n =>
    if h : n ≠ 0 then (if c n h = i then coeff n p else 0) else 0
  have hq : ∀ i n, coeff n (q i) =
      if h : n ≠ 0 then (if c n h = i then coeff n p else 0) else 0 := fun _ _ => rfl
  have hd : ∀ i, X i ∣ q i := fun i => by
    rw [X_dvd_iff]
    intro m hm
    rw [hq]
    split_ifs with h1 h2
    · exact absurd (h2 ▸ hm) (hc m h1)
    · rfl
    · rfl
  choose g hg using hd
  refine ⟨g, ?_, fun i m => ?_⟩
  · ext n
    simp only [← hg]
    rw [map_add, map_sum, coeff_C]
    simp only [hq]
    by_cases h : n ≠ 0
    · simp [dif_pos h, if_neg h]
    · simp only [dif_neg h, Finset.sum_const_zero]
      push Not at h
      subst h
      simp
  · have h1 : coeff (Finsupp.single i 1 + m) (q i) = coeff m (g i) := by
      rw [hg, X_def, coeff_add_monomial_mul, one_mul]
    rw [← h1, hq]
    split_ifs <;> simp
end UpperTheory.V.UnitaryThreeInertia.Rel
