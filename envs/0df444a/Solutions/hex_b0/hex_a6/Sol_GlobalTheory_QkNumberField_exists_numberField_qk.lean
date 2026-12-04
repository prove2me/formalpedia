-- Prove2me | solution 1 for GlobalTheory.QkNumberField.exists_numberField_qk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:09:03.245486+00:00
-- url     : https://prove2.me/submissions/149ed356-83ca-4a19-b7f9-510fa071e1ee

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_6d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsPullQk
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Definitions.hex_a3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiEvenTauBimultDescendOfInjective
import Definitions.hex_7b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullDegCancelTowerOfFields
import Definitions.hex_a0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNumberFieldQkPointsComplexDegeneration
import Theorems.hex_61.hex_d8.Thm_GlobalTheory_QkNumberField_gtExt_gtExt
import Theorems.hex_df.hex_83.Thm_GlobalTheory_QkNumberField_exists_finite_qk
import Theorems.hex_74.hex_cf.Thm_GlobalTheory_QkNumberField_exists_isTower
import Theorems.hex_2c.hex_4d.Thm_GlobalTheory_QkNumberField_IsTower_exists_isPullQk
import Theorems.hex_75.hex_da.Thm_GlobalTheory_ArcPull_fracMap_algebraMap
import Theorems.hex_71.hex_86.Thm_GlobalTheory_ArcPull_pullQk_surjective
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_e2.hex_d8.Thm_GlobalTheory_DegPull_exists_isPullDeg
import Theorems.hex_b7.hex_10.Thm_GlobalTheory_Ex_ArcF_charZero
import Theorems.hex_6e.hex_e3.Thm_GlobalTheory_Ex_Full_charZero
import Theorems.hex_ce.hex_bf.Thm_GlobalTheory_FieldPull_nonempty_psiOn_field
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_f7.hex_50.Thm_GlobalTheory_PullDescent_tauBimult_desc
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_41.hex_a4.Thm_ReciprocityTheory_CA_DepthGE_of_ringEquiv
import Theorems.hex_2c.hex_d9.Thm_ReciprocityTheory_CA_IsCM_of_ringEquiv
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QkNumberField
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
namespace GlobalTheory.QkNumberField
theorem _root_.solution : Known → ∀ (K : Type) [Field K] [NumberField K] (σ₁ : K →+* ℂ) (D₁ : Out.DegPre K) (DC : Out.DegPre ℂ) (p : Out.IsPullDeg σ₁ D₁ DC) (n N : ℕ), 0 < n → 0 < N → DC.TauBimult → (∀ y, DC.c y ^ n = 1) → ∃ (K₂ : Type) (_ : Field K₂) (_ : NumberField K₂) (i : K →+* K₂) (σ₂ : K₂ →+* ℂ) (D₂ : Out.DegPre K₂) (q : Out.IsPullDeg i D₁ D₂) (p₂ : Out.IsPullDeg σ₂ D₂ DC), σ₂.comp i = σ₁ ∧ prj p₂ ≫ prj q = prj p ∧ ∀ k : ℕ, k ∣ N → ∀ x : Out.QkPt DC (FractionRing ℂ) k, ∃ x₂, GlobalTheory.ArcPull.IsPullQk p₂ x₂ x := by
  intro hK K _ _ σ₁ D₁ DC p n N _ hN hBC _
  have hG := hK.laws.globalFns
  have hB := PullDescent.tauBimult_desc hG σ₁.injective p hBC
  letI : Algebra (FractionRing K) (FractionRing ℂ) := (ArcPull.fracMap σ₁.injective).toAlgebra
  have hF : ArcPull.Compat σ₁ (FractionRing ℂ) := ArcPull.fracMap_algebraMap σ₁.injective
  let ε : FractionRing ℂ ≃ₐ[ℂ] ℂ := FractionRing.algEquiv ℂ ℂ
  have : IsAlgClosed (FractionRing ℂ) := IsAlgClosed.of_ringEquiv ℂ _ ε.symm.toRingEquiv
  let L := algebraicClosure (FractionRing K) (FractionRing ℂ)
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed (FractionRing K)
  have : CharZero L := algebraRat.charZero _
  obtain ⟨M, hM, H⟩ := exists_finite_qk (D := D₁) (L := L) hK.laws hB (Nat.cast_ne_zero.2 hN.ne')
  let i : K →+* M := (algebraMap (FractionRing K) M).comp (algebraMap K (FractionRing K))
  let f : M →+* FractionRing ℂ := L.val.toRingHom.comp M.val.toRingHom
  let σ₂ : M →+* ℂ := ε.toRingEquiv.toRingHom.comp f
  have e : (algebraMap ℂ (FractionRing ℂ)).comp σ₂ = f := RingHom.ext fun x => ε.injective (ε.commutes _)
  have hσ : σ₂.comp i = σ₁ := RingHom.ext fun r => (congrArg ε (hF r)).trans (ε.commutes _)
  have nf : NumberField M := by
    have : CharZero M := (RingHom.charZero_iff i.injective).1 inferInstance
    have : NumberField (FractionRing K) := NumberField.of_ringEquiv K _ (FractionRing.algEquiv K K).symm.toRingEquiv
    exact NumberField.of_module_finite (FractionRing K) M
  obtain ⟨D₂, q, -⟩ := DegPull.exists_isPullDeg hK.laws.polBaseChange K M i D₁ ⊤ (FieldPull.nonempty_psiOn_field D₁)
    trivial
  have key : ∀ (σ : K →+* ℂ) (hσ : σ₂.comp i = σ) (p : Out.IsPullDeg σ D₁ DC) (hF : ArcPull.Compat σ (FractionRing ℂ)),
      ∃ p₂ : Out.IsPullDeg σ₂ D₂ DC, prj p₂ ≫ prj q = prj p ∧
        ∀ k : ℕ, k ∣ N → ∀ x : Out.QkPt DC (FractionRing ℂ) k, ∃ x₂, GlobalTheory.ArcPull.IsPullQk p₂ x₂ x := by
    rintro _ rfl p hF
    obtain ⟨p₂, C⟩ := exists_isTower q p
    refine ⟨p₂, C.proj_eq, fun k hk x => ?_⟩
    have hk0 : k ≠ 0 := by rintro rfl; exact hN.ne' (Nat.eq_zero_of_zero_dvd hk)
    obtain ⟨x₁, rfl⟩ := ArcPull.pullQk_surjective p hG hF hB hBC x
    obtain ⟨x₀, rfl⟩ := ArcExt.exists_qkExt L.val.toRingHom (val_comp L) hB hK.laws (Nat.cast_ne_zero.2 hk0) x₁
    obtain ⟨z, rfl⟩ := H k hk x₀
    refine C.exists_isPullQk hG hB (fun _ => rfl) hF f (RingHom.ext fun _ => rfl) e z _ rfl ?_
    rw [← gtExt_gtExt _ (val_comp M) _ (val_comp L) f _ rfl]
    exact ArcPull.isPullGtF_pullGt p hG hF _
  obtain ⟨p₂, h₁, h₂⟩ := key σ₁ hσ p hF
  exact ⟨M, inferInstance, nf, i, σ₂, D₂, q, p₂, hσ, h₁, h₂⟩
end GlobalTheory.QkNumberField
