-- Prove2me | solution 1 for GlobalTheory.VacMove.isFockVacAt_trH
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:58:09.2835+00:00
-- url     : https://prove2.me/submissions/707abb71-49d9-4cc0-84cc-784a2eeff0ac

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_6a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomMapApply
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Definitions.hex_8a.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOrientedVacuumIsometryMovedLattices
import Theorems.hex_6c.hex_ae.Thm_GlobalTheory_Mem_Isom_IsoMat_pT_qT
import Theorems.hex_cb.hex_27.Thm_GlobalTheory_VacMove_cplxO_move
import Theorems.hex_5a.hex_23.Thm_GlobalTheory_VacMove_dRho_trH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open Formalism.DivisionValues (vw)
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.CMVal (IsHeckeL)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.SqTop
open GlobalTheory.ConstRatio (NegIdx Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MeasureTheory Matrix GlobalTheory.Mem.Isom GlobalTheory.TriMove
open Formalism.UG (cT cT_mul cT_one)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.VacMove
variable {D : D7} {S S' T T' : HSp D}
theorem solution (IS : IsoMat S S') (IT : IsoMat T T') (ψ : AddChar (AF D.host.F) ℂ) {θ : InfFam D} (hθ : IsInfFam θ)
    (τ : D.what₂.Tau) (sS : Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : Matrix (Fin T.rank) (Fin T.rank) ℂ) {f : WO S T → ℂ}
    (hf : IsFockVacAt (heisO ψ S T) θ τ (cplxO sS sT) f) :
    IsFockVacAt (heisO ψ S' T') θ τ (cplxO (cartMove IS τ sS) (cartMove IT τ sT)) (trH IS IT f) := by
  intro z'
  obtain ⟨z, rfl⟩ : ∃ z : Matrix (Fin T.rank) (Fin S.rank) ℂ, z' = IT.pT τ * z * IS.qT τ := by
    refine ⟨IT.qT τ * z' * IS.pT τ, ?_⟩
    calc z' = (IT.pT τ * IT.qT τ) * z' * (IS.pT τ * IS.qT τ) := by rw [IT.pT_qT, IS.pT_qT, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  unfold annih
  rw [cplxO_move, dRho_trH IS IT ψ hθ, dRho_trH IS IT ψ hθ]
  funext x
  exact congrFun (hf z) ((homMap IS IT).symm x)
