-- Prove2me | solution 1 for GlobalTheory.FewZeros.card_lt_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:19:11.116918+00:00
-- url     : https://prove2.me/submissions/4459a3c5-f8a4-4144-9469-8558e22543d0

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_ca.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemiAbelianTorsionFiniteAndClosedPointFiniteOrde
import Definitions.hex_f7.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowEqTorus
import Definitions.hex_31.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionZerosTwistLe
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusProdSec
import Definitions.hex_0c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ProdSurjectiveGeometricPoints
import Definitions.hex_35.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueOfIsAdicComplete
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_bb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionTranslateZerosLt
import Theorems.hex_34.hex_96.Thm_GlobalTheory_FewZeros_exists_sec_prod
import Theorems.hex_32.hex_b9.Thm_GlobalTheory_FewZeros_card_lt_field
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_78.hex_b3.Thm_GlobalTheory_exists_sec_nonzeroLocus_eq_of_lbIso
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.FewZeros
namespace GlobalTheory.FewZeros
theorem _root_.solution (h : Out.Laws) (h₂ : Out.Laws2) {S : Scheme.{0}} (P : Out.PolAV S) {K : Type} [Field K]
    [IsAlgClosed K] (r : Sp K ⟶ S) (θ : P.L.Sec) (hθ : ∃ x ∈ Out.nonzeroLocus θ, P.A.hom x ∈ Set.range r)
    {N n g m : ℕ} (hg : P.g ≤ g) (hN : 4 ≤ N) (hn : (n : K) ≠ 0) (hb : m * (N ^ g * g.factorial) < n ^ 2)
    (c : Over.mk r ⟶ P.A) :
    m * Nat.card {b : Over.mk r ⟶ P.A // b ^ n = 1 ∧ ¬ ⊤ ≤ (c * b).left ⁻¹ᵁ Out.nonzeroLocus θ} <
      Nat.card {b : Over.mk r ⟶ P.A // b ^ n = 1} := by
  obtain ⟨P', π, hπ, hg', hmul, w, hw⟩ := h.polBaseChange S (Sp K) r P
  obtain ⟨s₀, hs₀⟩ : ∃ s : (P.L.pull π).Sec, ∀ y, y ∈ Out.nonzeroLocus s ↔ ∀ _ : PUnit, π y ∈ Out.nonzeroLocus θ :=
    exists_sec_prod P.isLB θ (fun _ : PUnit => π) fun _ _ _ => rfl
  obtain ⟨s, hs⟩ := exists_sec_nonzeroLocus_eq_of_lbIso P'.isLB (LB.isLB_linComb P.isLB _ _)
    (LBIso.symm ⟨w, hw⟩) s₀
  have hs' : Out.nonzeroLocus s = π ⁻¹ᵁ Out.nonzeroLocus θ :=
    hs.trans (TopologicalSpace.Opens.ext (Set.ext fun y => (hs₀ y).trans ⟨fun h => h ⟨⟩, fun h _ => h⟩))
  let φ : (Out.baseOver (Sp K) ⟶ P'.A) → (Over.mk r ⟶ P.A) := fun x => Over.homMk (x.left ≫ π) (by
    change (x.left ≫ π) ≫ P.A.hom = r
    rw [Category.assoc, hπ.w, ← Category.assoc, Over.w x]
    exact Category.id_comp _)
  have hφ : Function.Bijective φ := by
    refine ⟨fun x y e => Over.OverMorphism.ext (hπ.hom_ext (congrArg (·.left) e)
      ((Over.w x).trans (Over.w y).symm)), fun x => ?_⟩
    exact ⟨Over.homMk (hπ.lift x.left (𝟙 _) ((Over.w x).trans (Category.id_comp _).symm)) (hπ.lift_snd _ _ _),
      Over.OverMorphism.ext (hπ.lift_fst _ _ _)⟩
  have hmul' : ∀ x y, φ (x * y) = φ x * φ y := fun x y => by
    let u : Over.mk r ⟶ Over.mk ((Out.baseOver (Sp K)).hom ≫ r) := Over.homMk (𝟙 _) (by simp)
    have e : ∀ x, φ x = u ≫ Out.toBase hπ.w x := fun x => Over.OverMorphism.ext (Category.id_comp _).symm
    rw [e, e, e, hmul, MonObj.comp_mul]
  let ψ : (Out.baseOver (Sp K) ⟶ P'.A) ≃* (Over.mk r ⟶ P.A) := MulEquiv.ofBijective (MonoidHom.mk' φ hmul') hφ
  obtain ⟨c, rfl⟩ := ψ.surjective c
  have hp : ∀ b, ψ b ^ n = 1 ↔ b ^ n = 1 := fun b => by rw [← map_pow, ψ.map_eq_one_iff]
  have H := card_lt_field h h₂ P' s (by
    obtain ⟨x, hx, z, hz⟩ := hθ
    obtain ⟨y, hy, -⟩ := Scheme.exists_preimage_of_isPullback hπ x z hz.symm
    exact ⟨y, by rw [hs']; change π y ∈ Out.nonzeroLocus θ; rwa [show π y = x from hy]⟩) (hg'.trans_le hg) hN hn hb c
  rw [← Nat.card_congr (ψ.toEquiv.subtypeEquiv (p := fun b => b ^ n = 1) (q := fun b => b ^ n = 1)
    fun b => (hp b).symm), ← Nat.card_congr (ψ.toEquiv.subtypeEquiv
      (p := fun b => b ^ n = 1 ∧ ¬ ⊤ ≤ (c * b).left ⁻¹ᵁ Out.nonzeroLocus s)
      (q := fun b => b ^ n = 1 ∧ ¬ ⊤ ≤ (ψ c * b).left ⁻¹ᵁ Out.nonzeroLocus θ) fun b => ?_)]
  · exact H
  · refine and_congr (hp b).symm ?_
    rw [hs']
    change _ ↔ ¬ ⊤ ≤ (ψ c * ψ b).left ⁻¹ᵁ Out.nonzeroLocus θ
    rw [← map_mul]
    rfl
end GlobalTheory.FewZeros
