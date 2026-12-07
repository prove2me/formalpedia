-- Prove2me | solution 1 for ThetaProjectionIdempotent.CompanionTheory.Member.ThetaDownProjection.proj_thDn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:08:44.741892+00:00
-- url     : https://prove2.me/submissions/8958347b-2863-4f93-a9dc-b77bbcc331a7

import Mathlib
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_a3.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RationalRowTestKernel
import Definitions.hex_17.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftSchurMultiplierCompatibility
import Definitions.hex_79.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ActEqTranslate
import Definitions.hex_ef.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcFiniteAndSchurMult
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_4c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProjectionOfFunctorialityAdopted
import Theorems.hex_f4.hex_59.Thm_ThetaProjectionIdempotent_CompanionTheory_Member_ThetaDownProjection_thDn_act
import Theorems.hex_f4.hex_25.Thm_ThetaProjectionIdempotent_CompanionTheory_Member_ThetaDownProjection_sum_act
import Theorems.hex_65.hex_31.Thm_ThetaProjectionIdempotent_CompanionTheory_Member_ThetaDownProjection_heckeProjector_idempotent_compositeLift
import Theorems.hex_d0.hex_ec.Thm_Formalism_L2_DIV_level_idempotent_bot
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ThetaProjectionIdempotent
open GlobalTheory.RowClaim
open ThetaProjectionIdempotent.CompanionTheory ThetaProjectionIdempotent.CompanionTheory.Member ThetaProjectionIdempotent.CompanionTheory.Member.ThetaDownProjection
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct
open GlobalTheory.ChainEquiv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m} {Ks : Type} [Field Ks]
  [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
set_option maxHeartbeats 1000000
namespace ThetaProjectionIdempotent.CompanionTheory.Member.ThetaDownProjection
theorem _root_.solution (hP : GlobalTheory.Published.CuspRapidDecay) (hC : GlobalTheory.Hk3.Core R F) (t : T0) (x : A.fam.amb.FR t)
    (hx : x ∈ (A.fam.R t).goodF A.fam.X) (v : SmT (R.MY 0)) :
    R.e0 (R.thDn t (R.jX t x) v) = R.thDn t (R.jX t x) v := by
  obtain ⟨y, hy⟩ := hx
  rw [goodAt, level_idempotent_bot, mul_one] at hy
  have h : R.thDn t (R.jX t x) v = R.e0 (R.thDn t (R.jX t y) v) := by
    rw [← hy]
    exact sum_act (R.jX t) (R.thDn t) (fun g => (A.fam.R t).r g) _ (fun g => (idemOf A.X).coeff g) y v
      fun g => thDn_act hP hC t g y v
  rw [h]
  exact heckeProjector_idempotent_compositeLift hC t _ v
end ThetaProjectionIdempotent.CompanionTheory.Member.ThetaDownProjection
