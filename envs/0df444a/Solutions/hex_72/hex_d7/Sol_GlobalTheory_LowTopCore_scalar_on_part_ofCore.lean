-- Prove2me | solution 1 for GlobalTheory.LowTopCore.scalar_on_part_ofCore
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:20:05.97283+00:00
-- url     : https://prove2.me/submissions/7155189e-bf25-4232-9c0e-d18ec67ee514

import Mathlib
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_7f.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RealisedChainTorusEq
import Definitions.hex_a8.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookPlusLeMainTerm
import Definitions.hex_c1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicScalarBase
import Definitions.hex_91.hex_68.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_LevelVectorSizeBounds
import Definitions.hex_ca.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalLevelEigenpartsAndConjugateCharactersStatement
import Definitions.hex_a4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftAdjointEigenvalueLowerBoundBaseEmbedding
import Theorems.hex_d6.hex_66.Thm_GlobalTheory_LowTopCore_isLift_of_ofCore
import Theorems.hex_d8.hex_3e.Thm_GlobalTheory_LowTopCore_scalar_of_lift_ofCore
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_9f.hex_c2.Thm_GlobalTheory_BaseScalar_adjLev_triv
import Theorems.hex_60.hex_aa.Thm_GlobalTheory_BaseScalar_typePart_base
import Theorems.hex_02.hex_48.Thm_GlobalTheory_LiftLower_typePart_base
import Theorems.hex_8f.hex_62.Thm_GlobalTheory_LowTopBound_hookPlus_le_mainTerm
import Theorems.hex_82.hex_89.Thm_GlobalTheory_LowTopBound_scalar_of_ne_bot
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module MeasureTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links
open Formalism.IndefR.Cx Formalism.IndefR.FWT Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.IndefR.Mult
open GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.FormTies GlobalTheory.BigOn
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.Survey.LevelVectorSizeBounds
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LowTopCore
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
namespace GlobalTheory.LowTopCore
theorem _root_.solution {F : Face D A} (hA : GlobalTheory.LowRow.AdelC R F) (h : GlobalTheory.Hk3.Core R F)
    (hp : PrimeToHost R A.μ0) (i : Fin D.R.m) (b : ℝ) (hb : Sizes D i b)
    (th : (R.HV i A.μ0).H →ₗ[ℂ] (R.HW i (sg0 D A)).H) (hth : ∀ x, (R.HW i (sg0 D A)).e (th x) = R.thF i A.μ0 x)
    (c : GlobalTheory.IndefiniteRowSideFullHecke.PolarisedDualSystem.Sys D) :
    ∃ l : ℝ, Real.exp (lowB D i b) ≤ l ∧
      ∀ y ∈ GlobalTheory.LiftLower.partH R i (sg0 D A) c, th (LinearMap.adjoint th y) = (l : ℂ) • y := by
  have e := GlobalTheory.LiftLower.typePart_base h.lev i (sg0 D A) c
  have h1 := scalar_of_lift_ofCore R hA h i b hb A.μ0 hp th (isLift_of_ofCore R h i A.μ0 th hth) c
  have h2 := GlobalTheory.BaseScalar.adjLev_triv R th
  have h3 : lowB D i b ≤ mainTerm D i (sg0 D A) -
      8 * (D.R.f : ℝ) * (D.R.nV : ℝ) ^ 2 * Lp D b := sub_le_sub_right (GlobalTheory.LowTopBound.hookPlus_le_mainTerm R i) _
  exact GlobalTheory.LowTopBound.scalar_of_ne_bot th _ _ h2 _ _ e _ _ h3 h1
end GlobalTheory.LowTopCore
