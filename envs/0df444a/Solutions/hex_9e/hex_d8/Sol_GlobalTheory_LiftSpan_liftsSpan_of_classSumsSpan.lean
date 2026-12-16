-- Prove2me | solution 1 for GlobalTheory.LiftSpan.liftsSpan_of_classSumsSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:00:19.191345+00:00
-- url     : https://prove2.me/submissions/0b069035-74df-41b6-92a4-33c56c6cad8c

import Mathlib
import Definitions.hex_6d.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneMapOfOfPtIdent
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_e4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsIndependentAndSpan
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsSpanOfClassSumsSpan
import Theorems.hex_59.hex_2b.Thm_GlobalTheory_LiftSpan_value_mem_span
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.LiftSpan
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.IndefR.Mult Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.OneMapTuples GlobalTheory.OneMapAll
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
namespace GlobalTheory.LiftSpan
theorem _root_.solution (hP : GlobalTheory.Published.CuspRapidDecay) (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL]
    (R : RealDat D A T.Q.c.F) (F : Face D A) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1))
    (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec) (O : ∀ i, OMDat T.toCore R i Unit (fun _ => A.μ0))
    (i : Fin D.R.m) (hsz : 8 * D.R.f * D.R.r + 4 ≤ D.R.nV) (hR : R.Char F) (hW : Nonempty (FWTie T R κ v₀))
    (hO : OMPins T R κ v₀ O i) (h0 : OneMapRow0 T R κ v₀ O i) (hspan : ClassSumsSpan (O i) (κ i)) :
    LiftsSpan R i (v₀ i (sg0 D A)) :=
  fun t _ => value_mem_span hP T R F κ v₀ O i hsz hR hW hO h0 hspan _ (hR.thP.thF_mem i t _)
end GlobalTheory.LiftSpan
