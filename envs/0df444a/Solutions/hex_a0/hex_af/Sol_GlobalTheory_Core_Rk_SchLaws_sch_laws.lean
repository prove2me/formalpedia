-- Prove2me | solution 1 for GlobalTheory.Core.Rk.SchLaws.sch_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T04:45:43.030477+00:00
-- url     : https://prove2.me/submissions/7cd8d940-d399-4f27-804f-7130d6abe48b

import Mathlib
import Definitions.hex_24.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HeckeFormNSOfHeckeForm
import Definitions.hex_be.hex_8f.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SkewGramHalfModule
import Definitions.hex_9e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedModelFormulasWittSourceProof
import Definitions.hex_72.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchrodingerFunctionUnitaryLeviRadicalActions
import Theorems.hex_ce.hex_de.Thm_GlobalTheory_Core_Rk_SchLaws_isWeilDatumO_zero_one
import Theorems.hex_ae.hex_6d.Thm_GlobalTheory_Core_Rk_SchLaws_chr_gramOf_eq
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_99.hex_de.Thm_Formalism_MainNotions_BridgeCSchur_SqRep_inv_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_04.hex_f2.Thm_GlobalTheory_Core_Rk_SWLaw_mixS_dblDec_zero
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_87.hex_da.Thm_GlobalTheory_MixSourceFormulas_mixed_source
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_NatMulMemUnitaryExistence_target
import Theorems.hex_38.hex_c7.Thm_GlobalTheory_PowEntryCommutator_target
import Theorems.hex_1b.hex_c2.Thm_GlobalTheory_TowerRestrictScalar_inv_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal ENNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP GlobalTheory.Core.Rk.SWLaw
open GlobalTheory.Core.Rk.SW
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.SchLaws
variable {D : D7}
namespace GlobalTheory.Core.Rk.SchLaws
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (A B : HSp D) (χB : (AE D)ˣ →* Circle) (omh : WRep (dblSp A) B), IsWeilDatumO ψ (dblSp A) B 1 χB omh → ∀ (ν : Measure (WO A B)) (𝓨 : Set (WO A B)), IsCovolOne (ratL B A) ν 𝓨 → ∀ f, IsThetaFunO ψ (dblSp A) B f → (∀ h x, sch ψ A B ν 𝓨 (omh (1, h) f) x = sch ψ A B ν 𝓨 f (mt B h⁻¹ ⬝ x)) ∧ (∀ (m : GL (Fin A.rank) (AE D)) x, sch ψ A B ν 𝓨 (omh ((dblDec A).levi m, 1) f) x = ((χB⁻¹ (Matrix.GeneralLinearGroup.det m) : Circle) : ℂ) * npow (absA D (Matrix.GeneralLinearGroup.det m)) ((B.rank : ℂ) / 2) * sch ψ A B ν 𝓨 f (x ⬝ m.1)) ∧ (∀ c x, sch ψ A B ν 𝓨 (omh ((dblDec A).nC c, 1) f) x = chr ψ (gramOf B x) c * sch ψ A B ν 𝓨 f x) ∧ swSec A B omh ν 𝓨 f 1 = sch ψ A B ν 𝓨 f 0 := by
  intro D ψ A B χB omh hW ν 𝓨 hν f hf
  have h := GlobalTheory.MixSourceFormulas.mixed_source D ψ (dblSp A) (zeroSp D) B A.rank (dblDec A) 1 χB omh 1 hW
    (isWeilDatumO_zero_one hW) ν 𝓨 hν f hf
  refine ⟨fun g x => ?_, fun m x => ?_, fun c x => ?_, ?_⟩
  · rw [sch, h.target]
    rfl
  · rw [sch, h.levi, Pi.smul_apply, smul_eq_mul, MonoidHom.inv_apply, GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule.halfMod, GlobalTheory.Doubling.npow,
      Complex.ofReal_cpow (NNReal.coe_nonneg _)]
    push_cast
    rfl
  · rw [sch, h.centre, chr_gramOf_eq ψ A B]
    rfl
  · rw [sch, mixS_dblDec_zero, GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero.swSec, Prod.mk_one_one, map_one, Module.End.one_apply]
end GlobalTheory.Core.Rk.SchLaws
