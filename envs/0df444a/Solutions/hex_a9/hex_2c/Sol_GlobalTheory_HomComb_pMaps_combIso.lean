-- Prove2me | solution 1 for GlobalTheory.HomComb.pMaps_combIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:29:17.13895+00:00
-- url     : https://prove2.me/submissions/243f848f-ce68-4c3d-9d24-70e5f5f40936

import Mathlib
import Definitions.hex_57.hex_09.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PullRigIsSymmetric
import Definitions.hex_c2.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemUnitaryGroupIffIsIsometry
import Definitions.hex_17.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_KTrivOfUnimodular
import Definitions.hex_a1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLeftInverse
import Definitions.hex_bf.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaCubIsPullCubical
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_HomComb_gw_combIso
import Theorems.hex_7e.hex_a6.Thm_GlobalTheory_HomComb_gm_pullAlong
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_8e.hex_83.Thm_GlobalTheory_ringOfIntegers_coe_star
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.ringOfIntegers_coe_star



set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Serre GlobalTheory.CechPic GlobalTheory.HermTensorLB GlobalTheory.HomComb
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.HomComb
open ReciprocityTheory.ChartRestriction.G.Out
variable {X X' W W' Y Y' Y₀ Y₀' Z : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {Φ : W' ⟶ W}
  {J K : Type} [Fintype J] [Fintype K] {u : J → (W ⟶ X)} {u' : J → (W' ⟶ X')}
namespace GlobalTheory.HomComb
theorem _root_.solution (hu : ∀ i, u' i ≫ F = Φ ≫ u i) (δ : J → ℤ) {w : LB.Iso L' (L.pull F)} {ε : K → ℤ}
    {ψ' : K → (Y₀' ⟶ X')} {ψ : K → (Y₀ ⟶ X)} {a₀ : LB.Gen (LB.LinComb L' ψ' ε)} {t₀ : LB.Gen (LB.LinComb L ψ ε)}
    {h₀ : Y₀' ⟶ Y₀} (H : PMaps w ψ' ψ ε a₀ t₀ h₀) {φ' : K → (Y' ⟶ W')} {φ : K → (Y ⟶ W)} {h : Y' ⟶ Y}
    (hφ : ∀ k, φ' k ≫ Φ = h ≫ φ k) {ρ' : J → (Y' ⟶ Y₀')} {ρ : J → (Y ⟶ Y₀)}
    (hρ' : ∀ i k, φ' k ≫ u' i = ρ' i ≫ ψ' k) (hρ : ∀ i k, φ k ≫ u i = ρ i ≫ ψ k) (hh : ∀ i, h ≫ ρ i = ρ' i ≫ h₀) :
    PMaps (L := LB.LinComb L u δ) (L' := LB.LinComb L' u' δ) (combIso hu δ w) φ' φ ε
      (combGen L' u' δ φ' ε fun i => GeneratorPullback.pullAlong L' (u' i) (ρ' i) ψ' ε φ' (hρ' i) a₀)
      (combGen L u δ φ ε fun i => GeneratorPullback.pullAlong L (u i) (ρ i) ψ ε φ (hρ i) t₀) h := by
  intro Z r z p q hp hq
  have mp : (r ≫ h) z ∈ LB.wchart (LB.LinComb L u δ) φ p :=
    Set.mem_iInter.2 fun k => mem_of_comm (hφ k) (r z) (hp k)
  have mq : r z ∈ LB.wchart (LB.LinComb L' u' δ) φ' q := Set.mem_iInter.2 hq
  rw [gm_combGen L u δ φ ε _ (r ≫ h) z p mp, gm_combGen L' u' δ φ' ε _ r z q mq,
    Finset.prod_congr rfl fun k _ => congrArg (· ^ ε k) (gw_combIso hu δ w (r ≫ φ' k) z (p k) (q k) (hp k) (hq k))]
  simp only [← Finset.prod_zpow]
  rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gm_pullAlong _ _ _ _ _ _ _ _ _ _ _ (GeneratorPullback.box_le L u φ p i mp),
    gm_pullAlong _ _ _ _ _ _ _ _ _ _ _ (GeneratorPullback.box_le L' u' φ' q i mq), Category.assoc, hh, ← Category.assoc,
    H Z (r ≫ ρ' i) z (fun k => p k i) (fun k => q k i)
      (fun k => by
        have e := mem_of_comm (hu i).symm (φ' k (r z)) (Set.mem_iInter.1 (hp k) i)
        exact mem_of_comm (hρ' i k) (r z) (U := F ⁻¹ᵁ L.U (p k i)) e)
      (fun k => mem_of_comm (hρ' i k) (r z) (Set.mem_iInter.1 (hq k) i)),
    mul_zpow, ← Finset.prod_zpow]
  refine congrArg (· * _) (Finset.prod_congr rfl fun k _ => ?_)
  rw [← zpow_mul, ← zpow_mul, mul_comm, Category.assoc, Category.assoc, hρ']
end GlobalTheory.HomComb
