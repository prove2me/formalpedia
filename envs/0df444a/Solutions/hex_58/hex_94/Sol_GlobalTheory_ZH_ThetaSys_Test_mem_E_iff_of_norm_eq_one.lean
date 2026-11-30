-- Prove2me | solution 1 for GlobalTheory.ZH.ThetaSys.Test.mem_E_iff_of_norm_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:00:25.009192+00:00
-- url     : https://prove2.me/submissions/14e9a01f-3453-44bf-9ed8-2043993005a1

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
import Theorems.hex_68.hex_76.Thm_P2M_GlobalTheory_ZH_ThetaSys_norm___caed8bbe56a4
import Theorems.hex_a3.hex_4d.Thm_GlobalTheory_ZH_ThetaSys_Test_shortest_zero
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_06.hex_f8.Thm_GlobalTheory_ZH_mem_OO_iff
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open Classical
open GlobalTheory.ZH.ThetaSys
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)
variable {S}
namespace GlobalTheory.ZH.ThetaSys
namespace Test
theorem _root_.solution {p : ℕ} [Fact p.Prime] {y : S.R →+* PadicAlgCl p} (τ : S.Test p y)
    (hth : ∀ x, ‖y ⟨S.th x, S.th_mem x⟩‖ = 1) (hev : ∀ x i, ‖y ⟨S.ev x i, S.ev_mem x i⟩‖ = 1)
    (v : S.J → PadicAlgCl p) : v ∈ τ.E ↔ ∀ j, ‖v j‖ ≤ 1 := by
  have hδ : τ.δ = 1 := by
    obtain ⟨x, hx⟩ := τ.δ_max.1
    exact hx.symm.trans (hth x)
  have hT : S.perp τ.yy.ker = ⊥ := by
    rw [← τ.supp, hδ]
    simp [hth]
  have hq : ∀ α, (∀ v0, τ.q α ≤ τ.q (α + S.N • v0)) → Real.exp (τ.q α / S.N) = 1 := fun α hα => by
    obtain ⟨k, hk, h⟩ := τ.eq α hα
    have e : (⟨_, hk⟩ : S.R) = algebraMap o S.R S.ζ ^ (k.2 0).val * ⟨_, S.ev_mem 0 k.1⟩ :=
      Subtype.ext (by simpa using S.FF_eq_of_eq_bot hT _ k)
    rw [e, map_mul, map_pow, norm_mul, norm_pow, S.norm_ζ, hev, hδ, one_pow, _root_.one_mul, _root_.one_mul,
      Real.exp_neg] at h
    exact inv_eq_one.1 h.symm
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨α, l, i, hα, hl, rfl⟩ := h
      intro j
      rw [hq α hα] at hl
      simp only [S.proj_eq_one_of_eq_bot hT, Matrix.one_apply]
      split_ifs <;> simp [hl]
    | zero => simp
    | add a b _ _ ha hb => exact fun j => (mem_OO_iff _).1 (add_mem ((mem_OO_iff _).2 (ha j)) ((mem_OO_iff _).2 (hb j)))
    | smul c a _ ha => exact fun j => (mem_OO_iff _).1 (mul_mem c.2 ((mem_OO_iff _).2 (ha j)))
  · intro hv
    rw [← Finset.univ_sum_single v]
    refine sum_mem fun i _ => Submodule.subset_span ⟨0, v i, i, τ.shortest_zero, by simpa using hv i, ?_⟩
    funext j
    rw [S.proj_eq_one_of_eq_bot hT, Matrix.one_apply, Pi.single_apply]
    split_ifs <;> simp
end Test
end GlobalTheory.ZH.ThetaSys
