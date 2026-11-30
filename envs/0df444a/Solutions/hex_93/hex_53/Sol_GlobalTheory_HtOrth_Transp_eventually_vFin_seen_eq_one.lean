-- Prove2me | solution 1 for GlobalTheory.HtOrth.Transp.eventually_vFin_seen_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:19:35.064567+00:00
-- url     : https://prove2.me/submissions/695bfc5e-d5da-43ff-b2d9-40ad57e6136b

import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_15.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicVectorSizeSeenOrthogonalSummandLe
import Theorems.hex_9d.hex_e6.Thm_GlobalTheory_HtOrth_Transp_le_vFin
import Theorems.hex_96.hex_f4.Thm_GlobalTheory_HtOrth_Transp_eventually_bF_eq_one
import Theorems.hex_50.hex_04.Thm_GlobalTheory_HtOrth_Transp_vFin_mulVec_le
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_c7.hex_9d.Thm_GlobalTheory_AdelicU_absFin_mul_le
import Theorems.hex_05.hex_5c.Thm_GlobalTheory_AdelicU_eventually_absFin_le_one
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_Grow_ModGrowthExp_mono
import Theorems.hex_70.hex_fb.Thm_GlobalTheory_MixModel_mt_mul_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HtOrth GlobalTheory.HtOrth.Transp
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.HtOrth
open scoped NNReal
variable {D : D7}
namespace GlobalTheory.HtOrth.Transp
theorem _root_.solution (V : HSp D) (g : GA D V) {ξ : Fin V.rank → D.host.E} (hξ : ξ ≠ 0) :
    ∀ᶠ v in Filter.cofinite, vFin v (seen V g ξ) = 1 := by
  set u : Fin V.rank → AE D := fun i => incA D (ξ i) with hu
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hξ
  have h1 : ∀ᶠ v in Filter.cofinite, vFin v u ≤ 1 :=
    (Filter.eventually_all.2 fun i => eventually_absFin_le_one D.host.F (u i)).mono fun v hv =>
      Finset.sup_le fun i _ => hv i
  have h2 : ∀ᶠ v in Filter.cofinite, 1 ≤ absFin D.host.F v (compFin D.host.F D.host.E v (incA D (ξ i))) := by
    refine (eventually_absFin_le_one D.host.F (incA D (ξ i)⁻¹)).mono fun v hv => ?_
    have e : incA D (ξ i) * incA D (ξ i)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hi, map_one]
    have := absFin_mul_le D.host.F v (compFin D.host.F D.host.E v (incA D (ξ i)))
      (compFin D.host.F D.host.E v (incA D (ξ i)⁻¹))
    rw [← map_mul, e, map_one, absFin_one] at this
    exact this.trans (mul_le_of_le_one_right' hv)
  refine ((h1.and h2).and ((eventually_bF_eq_one (mt V g⁻¹)).and (eventually_bF_eq_one (mt V g)))).mono
    fun v hv => le_antisymm ?_ ?_
  · refine (vFin_mulVec_le _ u v).trans ?_
    rw [hv.2.1, one_mul]; exact hv.1.1
  · have e : u = mt V g *ᵥ seen V g ξ := by
      rw [seen, Matrix.mulVec_mulVec, GlobalTheory.MixModel.mt_mul_inv, Matrix.one_mulVec]
    refine hv.1.2.trans ((le_vFin u v i).trans ?_)
    rw [e]
    refine (vFin_mulVec_le _ _ v).trans ?_
    rw [hv.2.2, one_mul]
end GlobalTheory.HtOrth.Transp
