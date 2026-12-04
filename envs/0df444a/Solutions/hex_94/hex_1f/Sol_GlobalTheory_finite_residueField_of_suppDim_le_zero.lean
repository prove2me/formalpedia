-- Prove2me | solution 1 for GlobalTheory.finite_residueField_of_suppDim_le_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:07:21.931492+00:00
-- url     : https://prove2.me/submissions/a0078fd8-7121-412e-aa9f-d2d5346f9e8b

import Mathlib
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthRestrictScalarsEqSumInertiaDegOfSubset
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulEqMapOfIsCompactOfIsQuasiSeparated
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Theorems.hex_02.hex_46.Thm_GlobalTheory_length_coh_zero_eq_sum
import Theorems.hex_24.hex_5d.Thm_GlobalTheory_isNoetherian_of_locallyOfFiniteType_field
import Theorems.hex_2c.hex_d4.Thm_GlobalTheory_finiteCohTwists_of_suppDim_le_zero
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_ExactSeq_finite
import Theorems.hex_48.hex_69.Thm_GlobalTheory_FiniteCohTwists_finiteCoh
import Theorems.hex_b4.hex_ab.Thm_GlobalTheory_QCoh_mem_support_iff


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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh
universe u v
open GlobalTheory
variable {X : Scheme.{0}} {k : Type} [Field k] (f : X ⟶ Sp k)
variable [LocallyOfFiniteType f] [CompactSpace X] {F : X.Modules} [IsFiniteQC F]
namespace GlobalTheory
theorem _root_.solution (h : suppDim F ≤ 0) {x : X} (hx : x ∈ support F) :
    letI := algebraΓOfHom f
    letI := residueFieldAlgebraOver k x
    Module.Finite k (X.residueField x) := by
  letI := algebraΓOfHom f
  letI := residueFieldAlgebraOver k x
  have := isNoetherian_of_locallyOfFiniteType_field f
  have := (finiteCohTwists_of_suppDim_le_zero f h).finiteCoh.finite 0
  have h₀ : Module.length k (coh F 0) ≠ ⊤ := Module.length_ne_top
  rw [length_coh_zero_eq_sum k h] at h₀
  have h₁ := WithTop.sum_ne_top.1 h₀ x ((Set.Finite.mem_toFinset _).2 hx)
  have := mem_support_iff.1 hx
  have h₂ : Module.length k (X.residueField x) ≠ ⊤ := fun e =>
    h₁ (by rw [e]; exact ENat.mul_top Module.length_pos.ne')
  have := (isFiniteLength_iff_isNoetherian_isArtinian.1 (Module.length_ne_top_iff.1 h₂)).1
  infer_instance
end GlobalTheory
