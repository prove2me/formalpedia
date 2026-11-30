-- Prove2me | solution 1 for GroundTheory.Global.count_coeIdeal_eq_multiplicity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:17:52.136035+00:00
-- url     : https://prove2.me/submissions/6bff25d6-50e7-47ee-925e-323e5f2c3ebd

import Mathlib
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_68.hex_65.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology Filter
  MeasureTheory WithZero
open scoped NumberField.AdeleRing nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) {𝔪 : Ideal (𝓞 K)}
    (h𝔪 : 𝔪 ≠ ⊥) :
    FractionalIdeal.count K v (𝔪 : FractionalIdeal (𝓞 K)⁰ K) = multiplicity v.asIdeal 𝔪 := by
  have h0 : 𝔪 ≠ 0 := h𝔪
  rw [FractionalIdeal.count_coe K v h0, Ideal.count_associates_factors_eq h0 v.isPrime v.ne_bot,
    count_normalizedFactors_eq_multiplicity h𝔪]
end GroundTheory.Global
