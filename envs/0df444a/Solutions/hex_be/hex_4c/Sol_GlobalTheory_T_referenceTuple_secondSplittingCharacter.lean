-- Prove2me | solution 1 for GlobalTheory.T.referenceTuple_secondSplittingCharacter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:55:17.142438+00:00
-- url     : https://prove2.me/submissions/9e723964-e814-4361-bc8d-5969651250f1

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReferenceTupleSecondSplittingCharacter
import Mathlib
import Definitions.hex_2a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValRingLocRing
import Definitions.hex_1e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReferenceTupleSecondSplittingCharacterStatement
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_e5.hex_9f.Thm_GlobalTheory_LevelSeries_chiData_chrTh_base
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.LevelSeries
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : Formalism.L2.DIV.FamIn D.what₂.LL G Pl0 T0 D.R.m) (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (F : Face D A) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec), LawsJ T → R.toLevCh.Is A.μ0 → R.IsGrp F → R.IsFam → R.IsModels → R.IsThP → TieIn T R κ v₀ → ∀ (i : Fin D.R.m), VStd D i → ChiData (Lift.chrTh (R.toLevCh.mu A.μ0) R.eta ((i : ℕ) + 1)).2 (R.C.mu0 i * R.C.eta⁻¹) (D.host.g 0 * D.host.g 1) := by
  first | exact @GlobalTheory.LevelSeries.chiData_chrTh_base | exact GlobalTheory.LevelSeries.chiData_chrTh_base | (intros; apply GlobalTheory.LevelSeries.chiData_chrTh_base <;> assumption)
end _root_.GlobalTheory.T
