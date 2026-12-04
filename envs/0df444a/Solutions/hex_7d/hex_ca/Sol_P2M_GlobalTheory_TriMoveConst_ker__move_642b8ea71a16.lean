-- Prove2me | solution 1 for P2M_GlobalTheory_TriMoveConst_ker__move_642b8ea71a16
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:21:55.597482+00:00
-- url     : https://prove2.me/submissions/13451e6b-2726-4c63-90f8-bda96d62c187

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_6a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomMapApply
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Definitions.hex_a0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPureTensorIsometryMovedOrthonormal
import Definitions.hex_42.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConstSeesawTripleTransportIsometries
import Theorems.hex_fb.hex_54.Thm_GlobalTheory_TriMoveConst_thetaKO_omH
import Theorems.hex_f6.hex_1c.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_rank_eq
import Theorems.hex_bd.hex_e2.Thm_GlobalTheory_Mem_Isom_IsoMat_rank_eq
import Theorems.hex_77.hex_a8.Thm_GlobalTheory_T_fockPureTensor_isometry_moved_orthonormal
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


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
noncomputable section
open MeasureTheory GlobalTheory.TriMove GlobalTheory.Mem.Isom
open GlobalTheory GlobalTheory.TriMoveConst
variable {D : D7}
variable {T₀ : Type} {A A' WW B B' WW₁ : HSp D}
namespace GlobalTheory.TriMoveConst
theorem _root_.solution (IA : IsoMat B A) (IA' : IsoMat B' A') (IW : IsoMat WW₁ WW) (Y : Tri T₀ B B' WW₁)
    (ψ : AddChar (AF D.host.F) ℂ) (θ : Formalism.IndefR.Datum.InfFam D) (hθ : IsInfFam θ) (t : T₀) (P : PolF D WW₁.rank B'.rank)
    (h : GA D WW₁) (g : GA D B') :
    (triMove IA IA' IW Y).ker' ψ θ t (polMove IW.rank_eq IA'.rank_eq P) (IW.kap h) (IA'.kap g) = Y.ker' ψ θ t P h g := by
  have hF := GlobalTheory.T.fockPureTensor_isometry_moved_orthonormal ψ θ hθ false IA' IW Y.rA'.s Y.rA'.B Y.rW.s Y.rW.B (Y.f' t) P
  show thetaKO (omH IA' IW (Y.ω' t)) (IA'.kap g) (IW.kap h) (pureTensorO ψ θ (GlobalTheory.Grid.sgn false A') WW
      (fun τ => GlobalTheory.Grid.sgnM false (cartMove IA' τ (Y.rA'.s τ))) (fun τ => cartMove IW τ (Y.rW.s τ))
      (fun τ => basMove IA' τ (Y.rA'.B τ)) (fun τ => basMove IW τ (Y.rW.B τ)) (trH IA' IW (Y.f' t))
      (polMove IW.rank_eq IA'.rank_eq P)) =
    thetaKO (Y.ω' t) g h (pureTensorO ψ θ (GlobalTheory.Grid.sgn false B') WW₁ (fun τ => GlobalTheory.Grid.sgnM false (Y.rA'.s τ)) Y.rW.s Y.rA'.B
      Y.rW.B (Y.f' t) P)
  rw [hF, thetaKO_omH]
end GlobalTheory.TriMoveConst
