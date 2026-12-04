-- Prove2me | solution 1 for GlobalTheory.SplitPlace.adj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:56.274349+00:00
-- url     : https://prove2.me/submissions/dc26d973-7971-46da-8fc5-7ce0f01cf75d

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_87.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGaloisConjugatesHeckeCharTrivialOnRealIdel
import Definitions.hex_30.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralTensorAdelesEqAdelicCompletionOne
import Definitions.hex_ef.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCoordField
import Definitions.hex_ba.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValEqExpNegOne
import Definitions.hex_c3.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMatrixOfIsLattice
import Definitions.hex_cf.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarySupportedEquiv
import Definitions.hex_46.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AntitoneZeroOneEqOfSumEq
import Definitions.hex_14.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFinsetReps
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Theorems.hex_3e.hex_43.Thm_GlobalTheory_SplitPlace_fm_vec_inv
import Theorems.hex_f7.hex_7b.Thm_GlobalTheory_SplitPlace_hh_smul_left
import Theorems.hex_ca.hex_2a.Thm_GlobalTheory_SplitPlace_hh_smul_right
import Theorems.hex_ac.hex_59.Thm_GlobalTheory_SplitPlace_hh_fm
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_ed.hex_c0.Thm_GlobalTheory_LatDual_lamHat_selfDual_and_module


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SplitPlace
variable {D : D7}
namespace GlobalTheory.SplitPlace
theorem _root_.solution (V : HSp D) (a : RF D) (g : GA D V) (h : ∀ z ∈ LamHat V, a • fm V g *ᵥ z ∈ LamHat V) :
    ∀ y ∈ LamHat V, cf D a • fm V g⁻¹ *ᵥ y ∈ LamHat V := by
  intro y hy
  refine ((GlobalTheory.LatDual.lamHat_selfDual_and_module V).1 _).2 fun z hz => ?_
  have h1 := ((GlobalTheory.LatDual.lamHat_selfDual_and_module V).1 _).1 hy _ (h z hz)
  change hh V _ _ ∈ _ at h1 ⊢
  rw [hh_smul_left] at h1
  rwa [hh_smul_right, ← hh_fm V g, fm_vec_inv]
end GlobalTheory.SplitPlace
