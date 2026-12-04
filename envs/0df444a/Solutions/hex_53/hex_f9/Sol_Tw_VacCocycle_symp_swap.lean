-- Prove2me | solution 1 for Tw.VacCocycle.symp_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:54:27.561867+00:00
-- url     : https://prove2.me/submissions/dbb5bf8f-7516-41a9-bdf2-a1e725493278

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_4a.hex_b2.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_21.hex_20.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_AddCharHalfTraceTensorLatticeHeisenbergCocycle
import Theorems.hex_10.hex_92.Thm_Tw_VacCocycle_conj_hTens
import Theorems.hex_69.hex_f8.Thm_Tw_VacCocycle_trace_conj
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open IsDedekindDomain NumberField MeasureTheory Matrix
open Classical
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model HasExp SplitsFully Chars)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped GlobalTheory.VacAny
noncomputable section
open Tw Tw.VacCocycle
open _root_.GlobalTheory
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (c : A →ₐ[R] A)
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
namespace Tw.VacCocycle
theorem _root_.solution (hc : ∀ z, c (c z) = z) {JA : Matrix α α A} {JB : Matrix β β A}
    (hA : ∀ i j, c (JA j i) = JA i j) (hB : ∀ i j, c (JB j i) = -JB i j) {ξ : A} (hξ : ξ + c ξ = 1)
    (x y : Matrix α β A) :
    GlobalTheory.WeilM.symp (R := R) c ξ JA JB y x =
      GlobalTheory.WeilM.symp (R := R) c ξ JA JB x y + GlobalTheory.WeilM.symp (R := R) c (-1) JA JB x y := by
  unfold GlobalTheory.WeilM.symp
  rw [← trace_conj c hc, map_mul, conj_hTens c hc hA hB, ← map_add]
  congr 1
  linear_combination (-GlobalTheory.WeilM.hTens c JA JB x y) * hξ
end Tw.VacCocycle
