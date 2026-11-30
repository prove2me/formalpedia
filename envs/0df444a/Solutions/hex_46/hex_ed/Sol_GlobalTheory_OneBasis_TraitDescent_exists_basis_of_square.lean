-- Prove2me | solution 1 for GlobalTheory.OneBasis.TraitDescent.exists_basis_of_square
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:09:04.887611+00:00
-- url     : https://prove2.me/submissions/16603a05-2043-48c3-bc4c-53c3fb88ae29

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_0b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMoveMap
import Definitions.hex_3d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TraitSectionBasisDescendsFiniteDvrExtension
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.TraitDescent
open GlobalTheory.FieldBaseChange GlobalTheory.ThetaSpecialise TopologicalSpace
variable {W K W' K' M₀ M₁ M₀' M₁' : Type} [CommRing W] [CommRing K] [CommRing W'] [CommRing K']
  [AddCommGroup M₀] [Module W M₀] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₀'] [Module W' M₀']
  [AddCommGroup M₁'] [Module K' M₁'] {io : W →+* W'} {a : W →+* K} {a' : W' →+* K'} {io' : K →+* K'}
namespace GlobalTheory.OneBasis.TraitDescent
theorem _root_.solution (p : M₀ →ₛₗ[io] M₀') (j : M₀ →ₛₗ[a] M₁) (q : M₁ →ₛₗ[io'] M₁') (j' : M₀' →ₛₗ[a'] M₁')
    (hr : ∀ y, io' (a y) = a' (io y)) (hio : Function.Injective io) (comm : ∀ x, j' (p x) = q (j x))
    (hj' : Function.Injective j') {m : ℕ} (β : Fin m → W') (u v : Fin m → W) (hu : ∑ k, io (u k) * β k = 1)
    (huv : ∑ k, v k * u k = 1) (hβ : ∀ y, ∃ c : Fin m → W, y = ∑ k, io (c k) * β k)
    (span : ∀ t, ∃ d : Fin m → M₀, t = ∑ k, β k • p (d k))
    (indp : ∀ d : Fin m → M₀, ∑ k, β k • p (d k) = 0 → ∀ k, d k = 0)
    (indq : ∀ d : Fin m → M₁, ∑ k, a' (β k) • q (d k) = 0 → ∀ k, d k = 0)
    {n : ℕ} (b' : Fin n → M₀') (s : Fin n → M₁) (hs : ∀ i, j' (b' i) = q (s i))
    (hb : ∀ t, ∃! c : Fin n → W', t = ∑ i, c i • b' i) :
    ∃ b : Fin n → M₀, (∀ i, j (b i) = s i) ∧ ∀ t, ∃! c : Fin n → W, t = ∑ i, c i • b i := by
  choose d hd using fun i => span (b' i)
  have h₁ : ∀ i k, j (d i k) = a (u k) • s i := fun i k => by
    refine sub_eq_zero.1 (indq (fun k => j (d i k) - a (u k) • s i) ?_ k)
    have e : ∑ k, a' (β k) • q (a (u k) • s i) = q (s i) := by
      simp only [map_smulₛₗ, smul_smul, hr, ← map_mul, mul_comm (β _)]
      rw [← Finset.sum_smul, ← map_sum, hu, map_one, one_smul]
    simp only [map_sub, smul_sub, Finset.sum_sub_distrib, e]
    rw [← hs, hd i, map_sum, sub_eq_zero]
    simp only [map_smulₛₗ, comm]
  have h₂ : ∀ i, j (∑ k, v k • d i k) = s i := fun i => by
    simp only [map_sum, map_smulₛₗ, h₁, smul_smul, ← map_mul]
    rw [← Finset.sum_smul, ← map_sum, huv, map_one, one_smul]
  obtain ⟨b, h₂⟩ : ∃ b : Fin n → M₀, ∀ i, j (b i) = s i := ⟨_, h₂⟩
  have h₃ : ∀ i, p (b i) = b' i := fun i => hj' (by rw [comm, h₂, hs])
  refine ⟨b, h₂, fun t => ?_⟩
  obtain ⟨c', hc', hun⟩ := hb (p t)
  have up : ∀ c : Fin n → W, t = ∑ i, c i • b i → (fun i => io (c i)) = c' := fun c hc => hun _ (by
    rw [hc, map_sum]; simp only [map_smulₛₗ, h₃])
  refine existsUnique_of_exists_of_unique ?_ fun c₁ c₂ e₁ e₂ =>
    funext fun i => hio (congrFun ((up _ e₁).trans (up _ e₂).symm) i)
  choose c hc using fun i => hβ (c' i)
  have h₄ : ∀ k, u k • t = ∑ i, c i k • b i := fun k => by
    refine sub_eq_zero.1 (indp (fun k => u k • t - ∑ i, c i k • b i) ?_ k)
    simp only [map_sub, smul_sub, Finset.sum_sub_distrib, map_sum, map_smulₛₗ, smul_smul, Finset.smul_sum, h₃,
      mul_comm (β _)]
    rw [← Finset.sum_smul, hu, one_smul, Finset.sum_comm, hc', sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_smul, ← hc]
  refine ⟨fun i => ∑ k, v k * c i k, ?_⟩
  simp only [Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, ← h₄]
  simp only [smul_smul]
  rw [← Finset.sum_smul, huv, one_smul]
end GlobalTheory.OneBasis.TraitDescent
