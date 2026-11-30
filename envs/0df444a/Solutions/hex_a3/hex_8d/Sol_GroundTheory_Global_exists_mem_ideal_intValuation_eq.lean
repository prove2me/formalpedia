-- Prove2me | solution 1 for GroundTheory.Global.exists_mem_ideal_intValuation_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:57:35.985197+00:00
-- url     : https://prove2.me/submissions/06b179c8-f0fd-43e7-9ee5-e7e516434055

import Mathlib
import Definitions.hex_aa.hex_e5.Def_GroundTheory_GlobalFields_TateThesis_AdeleIdealMeasure
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_eb.hex_e4.Def_GroundTheory_GlobalFields_TateThesis_TraceDualLattice
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Theorems.hex_0e.hex_f8.Thm_GroundTheory_Global_eq_exp_of_le_of_not_le
import Theorems.hex_fa.hex_8d.Thm_GroundTheory_Global_intValuation_le_of_mem_ideal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Measure WithZero
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) {𝔞 : Ideal (𝓞 K)}
    (h𝔞 : 𝔞 ≠ ⊥) :
    ∃ y ∈ 𝔞,
      v.intValuation y = exp (-FractionalIdeal.count K v (𝔞 : FractionalIdeal (𝓞 K)⁰ K)) := by
  set n := (Associates.mk v.asIdeal).count (Associates.mk 𝔞).factors with hn
  have hnot : ¬ 𝔞 ≤ v.asIdeal ^ (n + 1) := by
    intro h
    have h' := (Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr h𝔞)
      v.associates_irreducible (k := n + 1)).not
    rw [← Associates.mk_pow, Associates.mk_le_mk_iff_dvd, Ideal.dvd_iff_le] at h'
    exact h'.mpr (by omega) h
  obtain ⟨y, hy, hyn⟩ := SetLike.not_le_iff_exists.mp hnot
  refine ⟨y, hy, eq_exp_of_le_of_not_le (intValuation_le_of_mem_ideal v h𝔞 hy) fun h ↦ hyn ?_⟩
  rw [← v.intValuation_le_pow_iff_mem]
  convert h using 2
  rw [FractionalIdeal.count_coe K v h𝔞, ← hn]
  push_cast
  ring
end GroundTheory.Global
