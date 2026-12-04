-- Prove2me | solution 1 for GlobalTheory.EigRam.bound_of_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:05:51.517223+00:00
-- url     : https://prove2.me/submissions/14dc3b70-34ca-42ee-9944-08dc2a6aed95

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_79.hex_0a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceIdem
import Definitions.hex_70.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ChartValJ
import Definitions.hex_79.hex_11.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_EigRamLift
import Definitions.hex_50.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_EigRamVal
import Definitions.hex_f9.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_EigRamData
import Definitions.hex_83.hex_90.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralChartFormalBiextensionGaugeBound
import Definitions.hex_2b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsRingOfIntegersLift
import Definitions.hex_9b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsRamifiedEigenLiftsOfChartDirections
import Theorems.hex_c7.hex_e5.Thm_GlobalTheory_EigRam_vV_pow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a4.hex_bc.Thm_Formalism_L2_Pj_nval_of_ne
import Theorems.hex_87.hex_1d.Thm_Formalism_L2_Pj_nval_zero
import Theorems.hex_59.hex_72.Thm_Formalism_L2_Pj_vV_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigRam
open NumberField IsLocalRing UniqueFactorizationMonoid Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf
namespace GlobalTheory.EigRam
theorem _root_.solution {V k : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field k] [Algebra V k]
    [IsFractionRing V k] (r q : V) (hq : q ≠ 0) (n a : ℕ) (hn : 0 < n) (hdvd : r ^ n ∣ q ^ a) (x : k)
    (hx : algebraMap V k r * x ∈ (algebraMap V k).range) (e : ℕ) :
    (((-((vV V (algebraMap V k q) : ℝ) / e * ((a : ℝ) / n))) : ℝ) : EReal) ≤ nval V e x := by
  by_cases hx0 : x = 0
  · rw [hx0, nval_zero]; exact le_top
  have hinj : Function.Injective (algebraMap V k) := IsFractionRing.injective V k
  obtain ⟨t, ht⟩ := hdvd
  have hqa : q ^ a ≠ 0 := pow_ne_zero _ hq
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hqa
    rw [ht, zero_pow hn.ne', zero_mul]
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hqa (by rw [ht, mul_zero])
  have hrk : algebraMap V k r ≠ 0 := (map_ne_zero_iff _ hinj).2 hr0
  have h1 : (a : ℤ) * vV V (algebraMap V k q) = n * vV V (algebraMap V k r) + vV V (algebraMap V k t) := by
    rw [← vV_pow, ← vV_pow, ← vV_mul (pow_ne_zero _ hrk) ((map_ne_zero_iff _ hinj).2 ht0), ← map_pow, ← map_pow,
      ← map_mul, ht]
  have h2 := ERam.vV_alg_nonneg (k := k) t
  obtain ⟨v, hv⟩ := hx
  have h3 := ERam.vV_alg_nonneg (k := k) v
  rw [hv, vV_mul hrk hx0] at h3
  have h4 : -((a : ℤ) * vV V (algebraMap V k q)) ≤ n * vV V x := by nlinarith
  have h5 : -((a : ℝ) * (vV V (algebraMap V k q) : ℝ)) ≤ n * (vV V x : ℝ) := by exact_mod_cast h4
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [nval_of_ne hx0, EReal.coe_le_coe_iff]
  have h6 : -((vV V (algebraMap V k q) : ℝ) * ((a : ℝ) / n)) ≤ (vV V x : ℝ) := by
    rw [← mul_div_assoc, ← neg_div, div_le_iff₀ hn']
    linarith
  have h7 := div_le_div_of_nonneg_right h6 (Nat.cast_nonneg (α := ℝ) e)
  refine le_trans (le_of_eq ?_) h7
  ring
end GlobalTheory.EigRam
