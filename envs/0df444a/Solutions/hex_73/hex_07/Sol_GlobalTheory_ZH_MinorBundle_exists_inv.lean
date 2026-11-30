-- Prove2me | solution 1 for GlobalTheory.ZH.MinorBundle.exists_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:55:36.699162+00:00
-- url     : https://prove2.me/submissions/67af1a7b-fba1-45e6-a568-311009145105

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_fa.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBundleOfDividingMaximalMinor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix GlobalTheory.ZH.DualLattice
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.MinorBundle
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : Subalgebra o Ω) {J : Type} [Fintype J] [DecidableEq J]
namespace GlobalTheory.ZH.MinorBundle
theorem _root_.solution {G : Matrix J J Ω} (hG : ∀ i j, G i j ∈ S) (h0 : G.det ≠ 0) (h1 : G.det⁻¹ ∈ S) :
    ∃ C : Matrix J J S, (Matrix.of fun i j => (⟨G i j, hG i j⟩ : S)) * C = 1 ∧ G⁻¹ = C.map S.val := by
  set G₀ : Matrix J J S := Matrix.of fun i j => (⟨G i j, hG i j⟩ : S)
  have e : G = S.val.toRingHom.mapMatrix G₀ := rfl
  have hd : (G₀.det : Ω) = G.det := by rw [e, ← RingHom.map_det]; rfl
  have hu : IsUnit G₀.det := IsUnit.of_mul_eq_one ⟨_, h1⟩ (Subtype.ext (by
    show (G₀.det : Ω) * G.det⁻¹ = 1
    rw [hd, mul_inv_cancel₀ h0]))
  refine ⟨G₀⁻¹, mul_nonsing_inv _ hu, Matrix.inv_eq_right_inv ?_⟩
  have := congrArg S.val.toRingHom.mapMatrix (mul_nonsing_inv _ hu)
  rw [map_mul, map_one] at this
  exact this
end GlobalTheory.ZH.MinorBundle
