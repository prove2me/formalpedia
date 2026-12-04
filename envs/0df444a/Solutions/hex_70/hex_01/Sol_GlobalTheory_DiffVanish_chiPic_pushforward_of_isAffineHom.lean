-- Prove2me | solution 1 for GlobalTheory.DiffVanish.chiPic_pushforward_of_isAffineHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T03:40:16.611649+00:00
-- url     : https://prove2.me/submissions/27e5d730-f9c6-49b3-ac6e-01f747184809

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_05.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsMvPolynomialOfIteratedBackwardDifferenceVa
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap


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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.Twist GlobalTheory.CechPic
universe v
open GlobalTheory
variable {X : Scheme.{0}} {k : Type v} [Field k] [Algebra k Γ(X, ⊤)] {F : X.Modules} {d : ℕ}
  {ι : Type} [Fintype ι] {L : ι → LB X} {M A B : LB X}
open GlobalTheory.DiffVanish
variable (h : DiffVanish (d + 1) (chiPic k F))
include h
namespace GlobalTheory.DiffVanish
theorem _root_.solution {Y : Scheme.{0}} [Algebra k Γ(Y, ⊤)] {f : X ⟶ Y}
    (hf : ∀ r : k, f.appTop (algebraMap k Γ(Y, ⊤) r) = algebraMap k Γ(X, ⊤) r) [IsAffineHom f]
    [F.IsQuasicoherent] :
    DiffVanish (d + 1) (chiPic k ((Scheme.Modules.pushforward f).obj F)) := by
  rw [GlobalTheory.chiPic_pushforward_of_isAffineHom hf]
  exact h.comap _
end GlobalTheory.DiffVanish
