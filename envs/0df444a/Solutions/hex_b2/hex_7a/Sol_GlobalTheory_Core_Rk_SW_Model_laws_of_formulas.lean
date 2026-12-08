-- Prove2me | solution 1 for GlobalTheory.Core.Rk.SW.Model.laws_of_formulas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:04:05.854199+00:00
-- url     : https://prove2.me/submissions/81fd3429-1db0-4752-b0c9-f294c526a06b

import Mathlib
import Definitions.hex_24.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HeckeFormNSOfHeckeForm
import Definitions.hex_60.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsParamFunOne
import Definitions.hex_c1.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingVectorFockPairIsCompactFinite
import Definitions.hex_96.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledThetaVectorFixedUnramifiedStabilizer
import Definitions.hex_99.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingSphericalVacuaToDoubledLatticeVacuum
import Definitions.hex_a0.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsThetaFunctionDoublingSeesawOfStandardChar
import Definitions.hex_46.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHaarCovolumeOneSkewHermitianAdelic
import Definitions.hex_de.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIsParamVecOne
import Definitions.hex_cc.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumOfSplittingCharacters
import Definitions.hex_17.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisPoleLEZeroOfLt_84748e682f59ac30
import Definitions.hex_be.hex_8f.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SkewGramHalfModule
import Definitions.hex_ea.hex_11.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_DblVacAtInhabited
import Theorems.hex_ce.hex_d2.Thm_GlobalTheory_Core_Rk_SW_Model_chr_gramOf
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_LiftsToSymplectic_levi
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.SW GlobalTheory.Core.Rk.SW.Model
open scoped ComplexConjugate Matrix NNReal ENNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP GlobalTheory.Core.Rk.SWLaw
variable {D : D7}
namespace GlobalTheory.Core.Rk.SW.Model
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {A B : HSp D} {χB : (AE D)ˣ →* Circle} {omh : WRep (dblSp A) B}
    {om₀ : WRep (zeroSp D) B} {ν : Measure (WO A B)} {𝓨 : Set (WO A B)} {f : WO (dblSp A) B → ℂ}
    (h : GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule.FormulasS (dblDec A) ψ χB omh om₀ ν 𝓨 f) :
    (∀ (m : GL (Fin A.rank) (AE D)) x, sch ψ A B ν 𝓨 (omh ((dblDec A).levi m, 1) f) x =
      ((χB⁻¹ (Matrix.GeneralLinearGroup.det m) : Circle) : ℂ) *
        npow (absA D (Matrix.GeneralLinearGroup.det m)) ((B.rank : ℂ) / 2) * sch ψ A B ν 𝓨 f (x ⬝ m.1)) ∧
    ∀ c x, sch ψ A B ν 𝓨 (omh ((dblDec A).nC c, 1) f) x = chr ψ (gramOf B x) c * sch ψ A B ν 𝓨 f x := by
  refine ⟨fun m x => ?_, fun c x => ?_⟩
  · rw [sch, h.levi, Pi.smul_apply, smul_eq_mul, MonoidHom.inv_apply, GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule.halfMod, GlobalTheory.Doubling.npow,
      Complex.ofReal_cpow (NNReal.coe_nonneg _)]
    push_cast
    rfl
  · rw [sch, h.centre, chr_gramOf ψ A B]
    rfl
end GlobalTheory.Core.Rk.SW.Model
