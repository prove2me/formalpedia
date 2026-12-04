-- Prove2me | solution 1 for GlobalTheory.ChainScalar.mem_mult0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:06:05.584759+00:00
-- url     : https://prove2.me/submissions/27552957-3eea-44d6-a3de-ac9fd6a07fe6

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_01.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultiplicityInnerProductUnitTwistedRightTranslat
import Definitions.hex_66.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultValueLeftContLevel
import Definitions.hex_1a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLevChiFlagLEqOne
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_49.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarMapMulRightOfMemCompactSubgroup
import Definitions.hex_28.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockDetSingleBlockSecondEqOneOfLe
import Definitions.hex_dc.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyCompactSecondCountableBorelCountable
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_78.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicativeInnerProductModel
import Definitions.hex_7d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelGroupActionOnAdelicFunctionsEqZeroOfNoLift
import Theorems.hex_f8.hex_e1.Thm_GlobalTheory_ChainScalar_rank_zeroth_component_eq
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_c1.hex_db.Thm_Formalism_IndefR_Mult_mem_multT
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_f3.hex_77.Thm_GlobalTheory_levG_twist_trivial_of_rank_eq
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChainScalar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}
namespace GlobalTheory.ChainScalar
theorem _root_.solution (t : T) (y : R.CC t 0) : PiTensorProduct.lift.symm y.1 ∈ Mult0 R := by
  obtain ⟨h2, h3⟩ := GlobalTheory.levG_twist_trivial_of_rank_eq (Yc D 0) (R.βY 0) D.R.r D.R.t (r_le_Y 0) rank_zeroth_component_eq R.Pg (R.Q t) R.triv
    R.chi (R.xiR t)
  have h2' : levS _ (R.βY 0) (R.datYt t 0 R.triv) = levS _ (R.βY 0) (R.dat0 R.triv) := congrArg SetLike.coe h2
  refine Submodule.span_mono (fun U h => ?_) ((mem_multT R.θ (R.MY 0) _ _ _).1 y.2)
  exact ⟨h.aut, h.cusp, fun v k hk g => (h.lev v k (h2' ▸ hk) g).trans (congrArg (· * U v g) (h3 k (h2 ▸ hk))), h.equiv, h.cont⟩
end GlobalTheory.ChainScalar
