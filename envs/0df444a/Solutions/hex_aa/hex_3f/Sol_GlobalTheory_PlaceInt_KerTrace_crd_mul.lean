-- Prove2me | solution 1 for GlobalTheory.PlaceInt.KerTrace.crd_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:20:26.319375+00:00
-- url     : https://prove2.me/submissions/7a80b6d4-a0ce-494a-b01d-d59cab88b9a7

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_2f.hex_54.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogChain
import Definitions.hex_50.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_CoeffEqZeroOfMemSpanPow
import Definitions.hex_f5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPowSpanXLeSpanFormalModuleMatrixStatement
import Definitions.hex_4d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpecStatement
import Definitions.hex_d5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsFiniteBasisPowerSeriesSubstFiniteColengthStatement
import Definitions.hex_d8.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_InvariantsAndTraceFiniteFreeDomainEndomorphismsStatement
import Definitions.hex_cc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalSeriesDescendsOfSplitKernelInvariantStatement
import Definitions.hex_69.hex_44.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DetJacobianFormalModuleMatrixEqConstMulUnitStatement
import Definitions.hex_36.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalMatrixKernelFiniteNcardEqRankStatement
import Definitions.hex_0e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLawsStatement
import Definitions.hex_69.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupTranslateAutomorphismAndMatrixKernelStatement
import Definitions.hex_1c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantDvdTraceOfJacobianFiniteColengthStatement
import Definitions.hex_e3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ImportsTer
import Definitions.hex_0c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_JacobianNonzeroSplittingOfProduct
import Theorems.hex_89.hex_be.Thm_GlobalTheory_PlaceInt_KerTrace_pullM_eq
import Theorems.hex_c4.hex_03.Thm_GlobalTheory_T_formalModuleMatrixApplyPoints_action_laws
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.KerTrace
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB V d O) {n : ℕ}
namespace GlobalTheory.PlaceInt.KerTrace
theorem _root_.solution (p q : Matrix (Fin n) (Fin n) O) (s : Fin n × Fin d) :
    crd B (p * q) s = MvPowerSeries.subst (crd B q) (crd B p s) := by
  have h1 := (GlobalTheory.T.formalModuleMatrixApplyPoints_action_laws V d O B n n p q _ _ pt_small pt_small).2.1
  have hq : ∀ b i, MvPowerSeries.constantCoeff (matV B q (fun j => pt V (n := n) d j) b i) ∈ maximalIdeal V :=
    fun b i => by rw [crd_const B q (b, i)]; exact zero_mem _
  have h2 := (GlobalTheory.T.formalModuleMatrixApplyPoints_action_laws V d O B n n p q _ _ hq hq).2.2.2.2.1 s.1 s.2
  rw [← pullM_eq]
  exact (congrFun (congrFun h1 s.1) s.2).trans h2.symm
end GlobalTheory.PlaceInt.KerTrace
