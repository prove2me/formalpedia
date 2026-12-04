-- Prove2me | solution 1 for GlobalTheory.UnitarySmVec.smoothVec_basic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:00:02.437063+00:00
-- url     : https://prove2.me/submissions/68aff6b1-4bc4-4c27-af5a-3baa7925c483

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsSubspaceStableSobolevFormDeriv
import Theorems.hex_ce.hex_b5.Thm_GlobalTheory_UnitarySmVec_re_mem
import Theorems.hex_d4.hex_c0.Thm_GlobalTheory_UnitarySmVec_im_mem
import Theorems.hex_4f.hex_27.Thm_GlobalTheory_UnitarySmVec_smFam_orbit
import Theorems.hex_c5.hex_a8.Thm_GlobalTheory_UnitarySmVec_smooth_add
import Theorems.hex_8a.hex_ef.Thm_GlobalTheory_UnitarySmVec_smooth_smul
import Theorems.hex_1b.hex_9b.Thm_GlobalTheory_UnitarySmVec_smooth_span
import Theorems.hex_a8.hex_05.Thm_GlobalTheory_UnitarySmVec_smooth_act
import Theorems.hex_c8.hex_87.Thm_GlobalTheory_UnitarySmVec_smooth_dRep
import Theorems.hex_0f.hex_ee.Thm_GlobalTheory_UnitarySmVec_hasDerivAt_dRep
import Theorems.hex_b6.hex_ac.Thm_GlobalTheory_UnitarySmVec_SmFam_hasDerivAt_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnitarySmVec
open Filter Topology
namespace GlobalTheory.UnitarySmVec
theorem _root_.solution : ∀ (n : ℕ) (Hm : Mt n) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Mt n → (H →L[ℂ] H)), Hm.IsHermitian → Hm.det ≠ 0 → IsURepOn (Formalism.QuantumDeterminants.UH Hm) σ → (∀ v ∈ Submodule.span ℂ {w | SmoothVec (lieH Hm) σ w}, SmoothVec (lieH Hm) σ v) ∧ ∀ v, SmoothVec (lieH Hm) σ v → (∀ g ∈ Formalism.QuantumDeterminants.UH Hm, SmoothVec (lieH Hm) σ (σ g v)) ∧ (∀ X ∈ lieH Hm, SmoothVec (lieH Hm) σ (dRep σ X v) ∧ HasDerivAt (fun t : ℝ => σ (NormedSpace.exp (t • X)) v) (dRep σ X v) 0) ∧ (∀ Z, SmoothVec (lieH Hm) σ (dRepC Hm σ Z v)) ∧ ∀ ℓ : H →ₗ[ℂ] ℂ, Sobolev₂ (lieH Hm) σ ℓ → ∀ X ∈ lieH Hm, HasDerivAt (fun t : ℝ => ℓ (σ (NormedSpace.exp (t • X)) v)) (ℓ (dRep σ X v)) 0 := by
  intro n Hm H _ _ _ σ hH hd hσ
  have hu : IsUnit Hm.det := isUnit_iff_ne_zero.2 hd
  exact ⟨fun v hv => smooth_span hv, fun v hv => ⟨fun g hg => smooth_act hu hσ hv hg,
    fun X hX => ⟨smooth_dRep hu hσ hv hX, hasDerivAt_dRep hu hσ hv hX⟩,
    fun Z => smooth_add (smooth_dRep hu hσ hv (re_mem hH hu Z)) (smooth_smul _ (smooth_dRep hu hσ hv (im_mem hH hu Z))),
    fun ℓ hℓ X hX => (smFam_orbit hu hσ hv hX).hasDerivAt_form hu hσ hℓ⟩⟩
end GlobalTheory.UnitarySmVec
