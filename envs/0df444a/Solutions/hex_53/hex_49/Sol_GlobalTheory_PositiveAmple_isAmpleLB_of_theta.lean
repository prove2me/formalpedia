-- Prove2me | solution 1 for GlobalTheory.PositiveAmple.isAmpleLB_of_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:23:07.706209+00:00
-- url     : https://prove2.me/submissions/204d6923-7773-4522-8549-08611cfd1cf2

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_6c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_UnimodularAndTangentOfIsAH
import Definitions.hex_29.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EvalDivOfIsHomogeneous
import Definitions.hex_19.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_RelAmpleThetaBundleProjectiveModel
import Definitions.hex_a1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsThetaSeriesApplyNeZeroOfLargeForm
import Definitions.hex_99.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearEquivOfLifting
import Definitions.hex_38.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HermFormSwapOfIsHermitian
import Definitions.hex_28.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsMonHomOfComplementary
import Definitions.hex_59.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfHermFormPos
import Theorems.hex_09.hex_1b.Thm_GlobalTheory_PositiveAmple_le_of_values
import Theorems.hex_bf.hex_f3.Thm_GlobalTheory_PositiveAmple_exists_sec_locus
import Theorems.hex_0f.hex_11.Thm_GlobalTheory_PositiveAmple_exists_complementary
import Theorems.hex_18.hex_5c.Thm_GlobalTheory_Cartier_IsRegularSec_secPow
import Theorems.hex_6b.hex_da.Thm_GlobalTheory_IsAmpleLB_exists_cover
import Theorems.hex_41.hex_1c.Thm_GlobalTheory_LatticeHom_le_preimage_nonzeroLocus_iff
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_d3.hex_8b.Thm_GlobalTheory_TorusEnd_exists_top_le_preimage_of_iSup_eq_top
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_e6.hex_6f.Thm_GlobalTheory_isAffineOpen_nonzeroLocus_inf
import Theorems.hex_0f.hex_28.Thm_GlobalTheory_isAmpleLB_of_relAmple_of_isAffine
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_9e.hex_b1.Thm_GlobalTheory_isReduced_of_smooth_complex
import Theorems.hex_7a.hex_87.Thm_GlobalTheory_nonzeroLocus_secPow
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_65.hex_fe.Thm_GlobalTheory_top_le_preimage_mono
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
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
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.PositiveAmple
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ}
namespace GlobalTheory.PositiveAmple
theorem _root_.solution (P : Out.PolAV (Sp ℂ)) (u : HolUnif P.A P.L g)
    {Hm : Matrix (Fin g) (Fin g) ℂ} {χ : u.Λ → ℂ} (h : u.IsAH Hm χ)
    (hsec : ∀ (k : ℕ) θ, u.IsThetaFn Hm χ k θ → ∃ s, u.IsFnPow k s θ)
    (hfn : ∀ (k : ℕ) s, ∃ θ, u.IsThetaFn Hm χ k θ ∧ u.IsFnPow k s θ) (f : P.A ⟶ P.A)
    (F : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) (hF : ∀ z, u.ex (F z) = u.ex z ≫ f) (κ : ℕ)
    (hpos : ∀ z, z ≠ 0 → (hermForm Hm (F z) (F z)).re < κ * (hermForm Hm z z).re) :
    IsAmpleLB (LB.LinComb P.L (K := Fin 2) ![𝟙 P.A.left, f.left] ![(κ : ℤ), -1]) := by
  have hsm := P.isAb.smooth
  have : IsReduced P.A.left := isReduced_of_smooth_complex _ P.A.hom hsm
  have hM := LB.isLB_linComb P.isLB (K := Fin 2) ![𝟙 P.A.left, f.left] ![(κ : ℤ), -1]
  have hL := isAmpleLB_of_relAmple_of_isAffine P.A P.isLB P.ample
  have hΛ : ∀ l ∈ u.Λ, F l ∈ u.Λ := fun l hl => by
    rw [← u.ker, hF, (u.ker l).2 hl, ← (u.ker 0).2 u.Λ.zero_mem, ← hF, map_zero]
  have le := le_of_values u.ex u.ex_onto
  obtain ⟨a, ha, m, s, hs, haff⟩ := hL.exists_cover
  obtain ⟨N₀, hN₀⟩ := exists_complementary u P.isLB h F hΛ κ hpos a
  have hN : 1 ≤ a * (N₀ + 1) := Nat.mul_pos ha N₀.succ_pos
  have hs' : ⨆ i, Out.nonzeroLocus (secPow (s i) (N₀ + 1)) = ⊤ := by
    simp only [nonzeroLocus_secPow _ N₀.succ_pos, hs]
  choose θ hθ hθs using fun i => hfn _ (secPow (s i) (N₀ + 1))
  have key : ∀ z₀, ∃ r : (lbPow (LB.LinComb P.L (K := Fin 2) ![𝟙 P.A.left, f.left] ![(κ : ℤ), -1])
      (a * (N₀ + 1))).Sec, ⊤ ≤ (u.ex z₀).left ⁻¹ᵁ Out.nonzeroLocus r ∧ IsAffineOpen (Out.nonzeroLocus r) := by
    intro z₀
    obtain ⟨i, hi⟩ := TorusEnd.exists_top_le_preimage_of_iSup_eq_top (u.ex z₀).left _ hs
    obtain ⟨θ₁, hθ₁, hθ₁s⟩ := hfn a (s i)
    have hmem := LatticeHom.le_preimage_nonzeroLocus_iff u P.isLB hθ₁s
    obtain ⟨G, hG0, hG⟩ := hN₀ (a * (N₀ + 1)) (N₀.le_succ.trans (Nat.le_mul_of_pos_left _ ha)) z₀
    choose t ht using fun j => hsec _ _ (hG _ _ (hθ j) hθ₁)
    obtain ⟨r, hr⟩ := exists_sec_locus u P.isLB f F hF κ _ _ hs' θ hθs (fun z => θ₁ z * G z) t ht
    refine ⟨r, (hr z₀).2 (mul_ne_zero ((hmem z₀).1 hi) hG0), ?_⟩
    have hle := le _ _ fun z hz => (hmem z).2 (left_ne_zero_of_mul ((hr z).1 hz))
    exact inf_eq_left.2 hle ▸ isAffineOpen_nonzeroLocus_inf (isLB_lbPow hM _) r (haff i)
  choose r hr hra using key
  refine ⟨hM, hL.compactSpace, fun x => ?_⟩
  obtain ⟨z, hz⟩ := TopologicalSpace.Opens.mem_iSup.1 (le ⊤ (⨆ z, Out.nonzeroLocus (r z))
    (fun z _ => top_le_preimage_mono _ (le_iSup (fun z => Out.nonzeroLocus (r z)) z) (hr z)) (Set.mem_univ x))
  exact ⟨_, hN, r z, hz, hra z⟩
end GlobalTheory.PositiveAmple
