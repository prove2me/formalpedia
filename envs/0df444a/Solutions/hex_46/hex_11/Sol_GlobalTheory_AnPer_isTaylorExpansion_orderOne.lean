-- Prove2me | solution 1 for GlobalTheory.AnPer.isTaylorExpansion_orderOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:55:57.181668+00:00
-- url     : https://prove2.me/submissions/a293fd21-0a93-4467-84cb-034ddf44eac0

import Mathlib
import Definitions.hex_49.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticChartsRealizationCompPointEq
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Definitions.hex_3a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTaylorExpansionOrderOne
import Theorems.hex_13.hex_96.Thm_GlobalTheory_AnPer_Hol_ev_apply
import Theorems.hex_d8.hex_94.Thm_GlobalTheory_AnPer_Hol_fn_comap
import Theorems.hex_03.hex_83.Thm_GlobalTheory_AnPer_Hol_fn_der
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TopologicalSpace CategoryTheory AlgebraicGeometry GlobalTheory.CatCoh GlobalTheory.Cris TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory GlobalTheory.AnPer
variable {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ}
namespace GlobalTheory.AnPer
theorem _root_.solution [DecidableEq I] {W : Opens (Tot I g)} {W₀ : Opens (Tot Empty g)}
    (hW : ∀ p ∈ W₀, ((0 : I → ℂ), p.2) ∈ W) (v : I → ℂ) :
    IsTay 1 (fun i ↦ v i • (DualNumber.eps : DualNumber ℂ)) (tay1 hW v) := by
  intro h p hp
  have hd : HasFDerivAt (fun z : I → ℂ ↦ h.fn (z, p.2))
      ((fderiv ℂ h.fn (0, p.2)).comp (ContinuousLinearMap.inl ℂ _ _)) 0 :=
    HasFDerivAt.comp (𝕜 := ℂ) (g := h.fn) (f := fun z : I → ℂ ↦ ((z, p.2) : Tot I g)) (0 : I → ℂ)
      (h.analytic _ (hW p hp)).differentiableAt.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℂ) (0 : I → ℂ) p.2)
  have e1 : Hol.ev p hp (resFib hW h) = h.fn (0, p.2) := by rw [Hol.ev_apply]; exact Hol.fn_comap _ _ _ _ hp
  have e2 : Hol.ev p hp (resFib hW (Hol.der (v, 0) h)) =
      ∑ i, v i * fderiv ℂ h.fn (0, p.2) (Pi.single i 1, 0) := by
    rw [Hol.ev_apply]
    refine (Hol.fn_comap _ _ _ _ hp).trans ((Hol.fn_der _ _ (hW p hp)).trans ?_)
    have : ((v, 0) : Tot I g) = ∑ i, v i • ((Pi.single i 1, 0) : Tot I g) := by
      ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [this, map_sum]; simp only [map_smul, smul_eq_mul]
  change evT _ p hp (_ + _) = _
  rw [map_add, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
    AlgHom.comp_apply, e1, e2]
  unfold GlobalTheory.PeriodFamily.taylor
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  congr 1
  · simp [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
  · rw [← (Equiv.funUnique (Fin 1) I).symm.sum_comp]
    simp [iteratedFDeriv_one_apply, hd.fderiv, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, Finset.sum_smul,
      smul_smul, mul_comm, Finset.mul_sum]
end GlobalTheory.AnPer
