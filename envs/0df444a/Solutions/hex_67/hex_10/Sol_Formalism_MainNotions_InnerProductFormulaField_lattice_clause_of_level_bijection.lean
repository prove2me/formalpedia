-- Prove2me | solution 1 for Formalism.MainNotions.InnerProductFormulaField.lattice_clause_of_level_bijection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:47:42.154053+00:00
-- url     : https://prove2.me/submissions/21c69a5b-2344-4f9b-bd63-d3ee1e8ff89f

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Theorems.hex_cf.hex_9a.Thm_Formalism_BasicNotions_DV_rhoUnit_one
import Theorems.hex_7f.hex_81.Thm_Formalism_BasicNotions_RowSide_kapOf_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InnerProductFormulaField
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Finset MeasureTheory
open Formalism.MainNotions.ZetaProductPairs (qE zetaProd idxPar Lpair)
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (Z : DivX D) (T : ThetaX D) (A : TH.ProvA) (X : Loc D)
variable {D} {T} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
variable (S : RowSide D EE) {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ EE) (ty : Fin n → D.what₂.FT) (V : LevObj T S)
namespace Formalism.MainNotions.InnerProductFormulaField
theorem _root_.solution (h : LevelIotaBijective S b ty) : S.RowLatticeBoundForBasis b ty (S.kapOf ty) := by
  refine ⟨fun μ => (h μ).1, S.kapOf_pos ty, fun _ => 1, rfl, fun _ => one_pos, DV.rhoUnit_one D, fun μ σ => ?_⟩
  rw [mul_one]
  exact (h μ).2 σ
end Formalism.MainNotions.InnerProductFormulaField
