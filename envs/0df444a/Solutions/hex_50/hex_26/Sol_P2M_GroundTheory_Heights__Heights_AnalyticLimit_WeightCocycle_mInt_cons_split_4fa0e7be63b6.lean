-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_mInt_cons_split_4fa0e7be63b6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:26:07.754217+00:00
-- url     : https://prove2.me/submissions/46615211-661a-45a2-88ae-961afdd0b16f

import Mathlib
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_de.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PWeightCocycle
import Theorems.hex_df.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_tupleOfList_cons_d1778116f50f
import Theorems.hex_4c.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_isPotential_tupleOfList_3a5216c536f0
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_6d.hex_59.Thm_ReciprocityTheory_AnForm_M_mIntAdd
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_da.hex_6f.Thm_ReciprocityTheory_AnForm_M_st_mInt_congr_phi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Finset
open ReciprocityTheory.AnForm.M
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.WeightCocycle
variable {X : Type} [TopologicalSpace X]
variable [CompactSpace X] [T2Space X]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.WeightCocycle
theorem _root_.solution {e : ℕ} (A : FinHolAtlas (e + 1) X) {a q : LocPot X} {v : X → ℝ}
    (ha : IsPotential A a) (hv : A.Smooth v) (hqv : ∀ z y, q.φ z y = a.φ z y + v y)
    (L : List (LocPot X)) (hL : ∀ x ∈ L, IsPotential A x) (g : X → ℝ) (hg : Continuous g) :
    mInt A (tupleOfList (e + 1) (q :: L)) g =
      mInt A (tupleOfList (e + 1) (a :: L)) g + mInt A (tupleOfList (e + 1) (LocPot.ofFun v :: L)) g := by
  have hw := isPotential_ofFun A v hv
  have h1 := isPotential_tupleOfList (n := e + 1) A (L := a :: L) (by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha
    · exact hL x hx)
  have h2 := isPotential_tupleOfList (n := e + 1) A (L := LocPot.ofFun v :: L) (by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hw
    · exact hL x hx)
  rw [tupleOfList_cons] at h1 h2
  rw [tupleOfList_cons, tupleOfList_cons, tupleOfList_cons,
    ← mIntAdd A a (LocPot.ofFun v) _ ha hw (isPotential_tupleOfList A hL) g
      (mIntegrableCont A _ h1 g hg) (mIntegrableCont A _ h2 g hg)]
  apply st_mInt_congr_phi
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · funext z y
    simp only [Fin.cons_zero]
    rw [hqv]
    rfl
  · rfl
end GroundTheory.Heights₂.Heights.AnalyticLimit.WeightCocycle
