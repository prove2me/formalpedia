-- Prove2me | solution 1 for GlobalTheory.DefTransfer.Glob.bc_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:58:40.181795+00:00
-- url     : https://prove2.me/submissions/52c40a97-f81d-47c7-b1bf-3a607ccfc9d9

import Mathlib
import Definitions.hex_cc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStableComplBot
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_b2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_QuotientMeasureEqChosenProbability
import Definitions.hex_fa.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnramifiedOfIsCMUnram
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinsetDefiniteUnitaryDoubleCosets
import Definitions.hex_e6.hex_a5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_OrthonormalBaseFrameNeg
import Definitions.hex_ab.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoDefiniteUnitaryAdelicUnitaryGroup
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR.Mult Formalism.UG GlobalTheory.SphPar GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefTransfer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DefTransfer GlobalTheory.DefTransfer.Glob
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
local notation "F₀" => maximalRealSubfield E
local notation "σ₀" => (IsCMField.complexConj E : E →ₐ[maximalRealSubfield E] E)
namespace GlobalTheory.DefTransfer.Glob
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (φ : R ≃+* S) (x : GL (Fin n) R) :
    bc φ.toRingHom x = 1 ↔ x = 1 := by
  refine ⟨fun h => Units.ext ((φ.mapMatrix (m := Fin n)).injective ?_), fun h => by rw [h, map_one]⟩
  rw [Units.val_one, map_one]
  exact congrArg Units.val h
end GlobalTheory.DefTransfer.Glob
