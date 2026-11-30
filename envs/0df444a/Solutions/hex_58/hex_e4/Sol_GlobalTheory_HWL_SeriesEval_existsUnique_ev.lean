-- Prove2me | solution 1 for GlobalTheory.HWL.SeriesEval.existsUnique_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:28:39.324287+00:00
-- url     : https://prove2.me/submissions/94d60b55-d2b4-4040-9952-ee3d4906d94e

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_c2.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueFixedPointOfAdicContraction
import Definitions.hex_49.hex_d2.Def_ReciprocityTheory_AdicCompleteness_IsAdicCompleteComapConstantCoeff
import Definitions.hex_7b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueEv
import Theorems.hex_93.hex_9e.Thm_GlobalTheory_HWL_SeriesEval_exists_ev
import Theorems.hex_db.hex_45.Thm_GlobalTheory_HWL_SeriesEval_ev_unique
import Theorems.hex_18.hex_e3.Thm_GlobalTheory_HWL_SeriesEval_ev_tendsto
import Theorems.hex_67.hex_31.Thm_GlobalTheory_Per_integers_completeDVR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.SeriesEval
open PowerSeries IsLocalRing Filter Topology
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
namespace GlobalTheory.HWL.SeriesEval
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (LL : FinExt l) (x : PowerSeries ↥LL.1),
    ‖((PowerSeries.constantCoeff x : ↥LL.1) : Om l)‖ < 1 →
    (∃! ev : PowerSeries ↥(OL LL) →ₐ[↥(OL LL)] PowerSeries ↥LL.1, ev PowerSeries.X = x) ∧
    ∀ ev : PowerSeries ↥(OL LL) →ₐ[↥(OL LL)] PowerSeries ↥LL.1, ev PowerSeries.X = x →
      ∀ (a : PowerSeries ↥(OL LL)) (k : ℕ), Filter.Tendsto (fun m : ℕ =>
        ((PowerSeries.coeff k (ev ((PowerSeries.trunc m a : Polynomial ↥(OL LL)) :
          PowerSeries ↥(OL LL))) : ↥LL.1) : Om l)) Filter.atTop
        (nhds ((PowerSeries.coeff k (ev a) : ↥LL.1) : Om l)) := by
  intro l _ LL x hx
  obtain ⟨_, hcomp, -⟩ := GlobalTheory.Per.integers_completeDVR l LL
  have hfin := LL.2
  have hn : ∀ y : ↥LL.1, ‖GlobalTheory.DiscEval.fieldEmb LL.1 y‖ = ‖(y : Om l)‖ := fun y => by
    rw [GlobalTheory.DiscEval.fieldEmb_apply, PadicComplex.norm_extends]
  have hi : ∀ r : ↥(OL LL), ‖algebraMap ↥LL.1 (Om l) (algebraMap ↥(OL LL) ↥LL.1 r)‖ ≤ 1 :=
    fun r => (hn r).ge.trans ((GlobalTheory.DiscEval.mem_integralClosure_iff_norm LL.1 r).1 r.2)
  let c : ↥(OL LL) := ⟨constantCoeff x,
    (GlobalTheory.DiscEval.mem_integralClosure_iff_norm LL.1 _).2 ((hn _).trans_le hx.le)⟩
  have hxc : constantCoeff x = algebraMap ↥(OL LL) ↥LL.1 c := rfl
  have hc : c ∈ maximalIdeal ↥(OL LL) := fun hu =>
    ((hn _).trans_lt hx).ne ((GlobalTheory.DiscEval.isUnit_iff_norm LL.1 c).1 hu)
  have hinst : ((OL LL).toAlgebra : Algebra ↥(OL LL) (↥LL.1)⟦X⟧) = MvPowerSeries.instAlgebra :=
    Algebra.algebra_ext _ _ fun r =>
      (PowerSeries.algebraMap_apply (R := ↥(OL LL)) (A := ↥LL.1) (r := r)).symm
  generalize ((OL LL).toAlgebra : Algebra ↥(OL LL) (↥LL.1)⟦X⟧) = inst at hinst ⊢
  subst hinst
  refine ⟨?_, fun ev hev a k =>
    ev_tendsto (algebraMap ↥LL.1 (Om l)) hi hc hx x hxc ev hev a k⟩
  obtain ⟨ev, hev⟩ := exists_ev hc x hxc
  exact ⟨ev, hev, fun ev' hev' => ev_unique hc x hxc ev' ev hev' hev⟩
end GlobalTheory.HWL.SeriesEval
