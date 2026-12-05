-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.exists_smulHom_eq_comp_idealSumMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:53:53.229558+00:00
-- url     : https://prove2.me/submissions/ccb33979-3af4-407e-9456-67ffeebbe8cf

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_8b.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemPullback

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE
attribute [local instance] algebraOfOver
variable {X Z : Scheme.{0}}
variable {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
namespace GlobalTheory.CompanionTheory.GE
theorem _root_.solution [X.Over (Spec (.of A))] (F : X.Modules) (J : Ideal A) {a : A}
    (ha : a ∈ J) : ∃ L : F ⟶ (⨁ fun _ : Fin (idealGenNum J) => F),
      GroundTheory.Arith.SchemeCoh.smulHom F (algebraMap A Γ(X, ⊤) a) = L ≫ idealSumMap F J := by
  rw [← GroundTheory.Arith.SchemeCoh.span_idealGen J] at ha
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 ha
  refine ⟨biproduct.lift fun k => GroundTheory.Arith.SchemeCoh.smulHom F (algebraMap A Γ(X, ⊤) (c k)), ?_⟩
  rw [GroundTheory.Arith.SchemeCoh.idealSumMap, biproduct.lift_desc, ← hc, map_sum,
    GroundTheory.Arith.SchemeCoh.smulHom_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, map_mul, GroundTheory.Arith.SchemeCoh.smulHom_comp_smulHom]
end GlobalTheory.CompanionTheory.GE
