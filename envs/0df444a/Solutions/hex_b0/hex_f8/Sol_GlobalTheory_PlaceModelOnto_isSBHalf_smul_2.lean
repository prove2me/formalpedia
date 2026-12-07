-- Prove2me | solution 2 for GlobalTheory.PlaceModelOnto.isSBHalf_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:32:04.309554+00:00
-- url     : https://prove2.me/submissions/340593d1-b34c-435e-8630-9f7f3ad65910

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_b3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVacuaLocalFactorsStableHeisenbergAwayStatement
import Definitions.hex_95.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalFactorMemSpanLocalHeisenbergTranslatesStatement
import Definitions.hex_38.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzBruhatHalfSpanModulatedTranslatesStatement
import Definitions.hex_dd.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceModelOntoLocal
import Definitions.hex_38.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitIdempotentBaseFunctionIdentity
import Theorems.hex_4e.hex_49.Thm_GlobalTheory_SymmetricBilinearHalf_sb_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PlaceModelOnto
variable {D : D7}
theorem _root_.solution {m n : ℕ} {a : AE D} {Λ : AddSubgroup (Mx D m n)} {Φ : Mx D m n → ℂ} (c : ℂ)
    (h : IsSBHalf a Λ Φ) : IsSBHalf a Λ (c • Φ) := by
  first
  | exact (GlobalTheory.SymmetricBilinearHalf.sb_smul c h)
  | (intros; exact (GlobalTheory.SymmetricBilinearHalf.sb_smul c h))
  | (apply GlobalTheory.SymmetricBilinearHalf.sb_smul <;> first | assumption | infer_instance)
