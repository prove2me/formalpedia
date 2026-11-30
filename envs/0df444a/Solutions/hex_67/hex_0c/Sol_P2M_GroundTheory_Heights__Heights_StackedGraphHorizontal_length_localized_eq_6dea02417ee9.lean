-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_length_localized_eq_6dea02417ee9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:59:54.405491+00:00
-- url     : https://prove2.me/submissions/61757a07-cdd8-4475-b4da-0c74770e386e

import Mathlib
import Definitions.hex_fe.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedGraph
import Definitions.hex_dd.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopSimpleStacked
import Definitions.hex_85.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphHorizontal
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.StackedGraphHorizontal
namespace GroundTheory.Heights₂.Heights.StackedGraphHorizontal
theorem _root_.solution {A : Type*} [CommRing A] {I J W : Ideal A} [W.IsPrime] (hIJ : I ≤ J)
    {s : A} (hs : s ∉ W) (hsJ : ∀ x ∈ J, s * x ∈ I) :
    Module.length (Localization.AtPrime W) (LocalizedModule W.primeCompl (A ⧸ I)) =
      Module.length (Localization.AtPrime W) (LocalizedModule W.primeCompl (A ⧸ J)) := by
  let π : (A ⧸ I) →ₗ[A] (A ⧸ J) := Submodule.factor hIJ
  let φ := IsLocalizedModule.map W.primeCompl (LocalizedModule.mkLinearMap W.primeCompl (A ⧸ I))
    (LocalizedModule.mkLinearMap W.primeCompl (A ⧸ J)) π
  have hπ : Function.Surjective π := by
    intro y
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective J y
    exact ⟨Submodule.mkQ I x, Submodule.factor_mk hIJ x⟩
  have hsurj : Function.Surjective φ := IsLocalizedModule.map_surjective _ _ _ π hπ
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    induction y using LocalizedModule.induction_on with
    | h m t =>
      obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective I m
      have hy' : LocalizedModule.mk (π (Submodule.mkQ I r)) t = 0 := by
        rw [← hy]
        exact (IsLocalizedModule.map_LocalizedModules W.primeCompl π _ t).symm
      rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hy' ⊢
      obtain ⟨u, hu⟩ := hy'
      refine ⟨⟨s, hs⟩ * u, ?_⟩
      rw [one_smul, smul_zero, smul_zero] at hu ⊢
      rw [Submodule.factor_mk, Submodule.mkQ_apply, Submonoid.smul_def, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero, smul_eq_mul] at hu
      have hI : s * (u * r) ∈ I := hsJ _ hu
      rw [Submodule.mkQ_apply, Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
        smul_eq_mul]
      simpa [mul_assoc] using hI
  exact (LinearEquiv.extendScalarsOfIsLocalization W.primeCompl (Localization.AtPrime W)
    (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩)).length_eq
end GroundTheory.Heights₂.Heights.StackedGraphHorizontal
