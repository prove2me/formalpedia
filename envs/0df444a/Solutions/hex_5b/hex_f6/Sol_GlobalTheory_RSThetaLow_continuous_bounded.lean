-- Prove2me | solution 1 for GlobalTheory.RSThetaLow.continuous_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:33:17.058985+00:00
-- url     : https://prove2.me/submissions/f1a2825b-4565-4e46-8d26-428b570ab097

import Mathlib
import Definitions.hex_f9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemContraIff
import Definitions.hex_98.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemBddFormsOfWithSmoothings
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_fa.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegrableInfMeasure
import Theorems.hex_1b.hex_d1.Thm_GlobalTheory_CuspBoundSiegel_cuspFormsBounded_of_rapidDecay
import Theorems.hex_4b.hex_0c.Thm_GlobalTheory_Petersson_mem_bddForms_of_withSmoothings
import Theorems.hex_8d.hex_ef.Thm_GlobalTheory_automorphicFormsFiniteGL
import Theorems.hex_81.hex_63.Thm_GlobalTheory_cuspRapidDecaySiegelGL_of_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.ThetaPoisson GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped ComplexConjugate nonZeroDivisors ContDiff
open GlobalTheory.RSTheta GlobalTheory.ShortVecDecay GlobalTheory.Petersson GlobalTheory.CuspQuot Topology
open GlobalTheory GlobalTheory.RSThetaLow
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.RSThetaLow
theorem _root_.solution {π : CuspSub E a} (hπ : π.IsUnitary) {φ : Sm E a} (hφ : φ ∈ withSmoothings π) :
    Continuous φ.1 ∧ ∃ C : ℝ, ∀ g, ‖φ.1 g‖ ≤ C := by
  obtain ⟨χ, hω, h⟩ := hπ
  have := mem_bddForms_of_withSmoothings (GlobalTheory.CuspBoundSiegel.cuspFormsBounded_of_rapidDecay
    (GlobalTheory.cuspRapidDecaySiegelGL_of_finite GlobalTheory.automorphicFormsFiniteGL)) hω (CuspSub.hasCentral_iff.1 h) hφ
  exact ⟨this.1, this.2.2.2⟩
end GlobalTheory.RSThetaLow
