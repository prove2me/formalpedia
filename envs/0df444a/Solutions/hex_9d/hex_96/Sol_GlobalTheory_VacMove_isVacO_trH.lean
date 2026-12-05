-- Prove2me | solution 1 for GlobalTheory.VacMove.isVacO_trH
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:01:03.873703+00:00
-- url     : https://prove2.me/submissions/85e07e7a-d3d4-448f-a941-3be6f89065da

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_6a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomMapApply
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Definitions.hex_8a.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOrientedVacuumIsometryMovedLattices
import Theorems.hex_3c.hex_b8.Thm_GlobalTheory_VacMove_exists_covolOne
import Theorems.hex_82.hex_eb.Thm_GlobalTheory_VacMove_isFockVacAt_trH
import Theorems.hex_68.hex_7e.Thm_GlobalTheory_VacMove_isLatVac_trH
import Theorems.hex_6b.hex_88.Thm_GlobalTheory_VacMove_isThetaFunO_trH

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
theorem solution (IS : IsoMat S S') (IT : IsoMat T T') (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D)
    (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ)
    (LS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (LT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E))
    {f : WO S T → ℂ} (hf : IsVacO ψ θ S T sS sT LS LT f) :
    IsVacO ψ θ S' T' (fun τ => cartMove IS τ (sS τ)) (fun τ => cartMove IT τ (sT τ)) (latMove IS LS) (latMove IT LT)
      (trH IS IT f) := by
  obtain ⟨hψ, hv⟩ := hf
  refine ⟨hψ, hv.inf, isThetaFunO_trH IS IT hv.theta, isLatVac_trH IS IT ψ LS LT _ hv.lat,
    fun τ => isFockVacAt_trH IS IT ψ hv.inf τ _ _ (hv.fock τ), ?_, fun p hp => ?_⟩
  · obtain ⟨p, hp⟩ := hv.norm.1
    obtain ⟨ν, 𝓖, h, -⟩ := exists_covolOne IS.symm IT.symm hp
    exact ⟨(ν, 𝓖), h⟩
  · obtain ⟨ν, 𝓖, h, e⟩ := exists_covolOne IS IT hp
    exact (e f).trans (hv.norm.2 (ν, 𝓖) h)
