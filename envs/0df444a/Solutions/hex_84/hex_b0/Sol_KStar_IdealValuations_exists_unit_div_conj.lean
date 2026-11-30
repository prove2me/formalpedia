-- Prove2me | solution 1 for KStar.IdealValuations.exists_unit_div_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:55:25.575454+00:00
-- url     : https://prove2.me/submissions/a8b91e42-5775-4116-8a5b-8be877a4de5b

import Definitions.hex_bf.hex_9c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_ConjCount
import Definitions.hex_cc.hex_1f.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_Residue
import Definitions.hex_02.hex_a0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_ExistsUnitDivConj
import Theorems.hex_fb.hex_33.Thm_KStar_IdealValuations_count_fromBase
import Theorems.hex_10.hex_24.Thm_KStar_IdealValuations_count_spanSingleton_conj
import Theorems.hex_4d.hex_87.Thm_KStar_IdealValuations_exists_unit_locAt_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.IsCMField NumberField.Units IsDedekindDomain
open scoped nonZeroDivisors
open KStar KStar.IdealValuations
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
namespace KStar.IdealValuations
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) {A b : IdealGroup K}
    (hA : A ∈ primeTo v) (hb : b ∈ fromBase K) {α : Kˣ}
    (h : A = toPrincipalIdeal (𝓞 K) K α * b) :
    ∃ u : (locAt v.asIdeal)ˣ, ((u : locAt v.asIdeal) : K) = (α : K) / complexConj K (α : K) := by
  have hc : complexConj K (α : K) ≠ 0 := by
    simp
  have key := (exists_unit_locAt_iff v (α / Units.mk0 _ hc)).mpr ?_
  · simpa using key
  obtain ⟨h1, h2⟩ := hA
  subst h
  have hb' := count_fromBase v hb
  have hα := count_spanSingleton_conj v (α : K)
  rw [Units.val_mul, FractionalIdeal.count_mul K _ (Units.ne_zero _) (Units.ne_zero _),
    coe_toPrincipalIdeal] at h1 h2
  rw [div_eq_mul_inv, map_mul, map_inv, Units.val_mul,
    FractionalIdeal.count_mul K _ (Units.ne_zero _) (Units.ne_zero _), Units.val_inv_eq_inv_val,
    FractionalIdeal.count_inv, coe_toPrincipalIdeal, coe_toPrincipalIdeal, Units.val_mk0, hα]
  omega
end KStar.IdealValuations
