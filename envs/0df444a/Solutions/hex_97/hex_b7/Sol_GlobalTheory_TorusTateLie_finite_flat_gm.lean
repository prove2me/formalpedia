-- Prove2me | solution 1 for GlobalTheory.TorusTateLie.finite_flat_gm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:54:07.934262+00:00
-- url     : https://prove2.me/submissions/d53f7c14-d0d4-4c0e-a9f2-ef06d4211f32

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIsPowGrpSplitTorus
import Definitions.hex_f6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTorusLeLieSpan
import Theorems.hex_a2.hex_c7.Thm_GlobalTheory_Diag_flat_mulN
import Theorems.hex_9a.hex_ff.Thm_GlobalTheory_Diag_isFinite_mulN
import Theorems.hex_83.hex_e3.Thm_GlobalTheory_GrpTangent_isFinite_mulN
import Theorems.hex_d6.hex_ea.Thm_GlobalTheory_GrpTangent_isPullback_torsion
import Theorems.hex_03.hex_1b.Thm_GlobalTheory_MulEtaleDvr_isPullback_torsion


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ChTor GlobalTheory.HTLat GlobalTheory.KernelNoTorsion GlobalTheory.HodgeTateTest GlobalTheory.PDiv GlobalTheory.SplitTorusPow
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorusTateLie
variable (C : Type) [Field C] {O : Type} [CommRing O] [Algebra O C] {X : Type} [AddCommGroup X]
namespace GlobalTheory.TorusTateLie
theorem _root_.solution (N : ℕ) (hN : 1 ≤ N) :
    IsFinite (torsion (GmO O) N).hom ∧ Flat (torsion (GmO O) N).hom :=
  ⟨MorphismProperty.of_isPullback (P := @IsFinite) (GrpTangent.isPullback_torsion (GmO O) N)
      (Diag.isFinite_mulN _ (ULift ℤ) (by omega)),
    MorphismProperty.of_isPullback (P := @Flat) (GrpTangent.isPullback_torsion (GmO O) N)
      (Diag.flat_mulN _ (ULift ℤ) (by omega))⟩
end GlobalTheory.TorusTateLie
