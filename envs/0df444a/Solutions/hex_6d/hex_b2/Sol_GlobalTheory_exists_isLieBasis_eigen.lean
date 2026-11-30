-- Prove2me | solution 1 for GlobalTheory.exists_isLieBasis_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:22:42.626136+00:00
-- url     : https://prove2.me/submissions/ae08e9ed-c6ab-4c2e-a763-50252be9ec0d

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_1a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ReductionSurjectiveOfIsNilpotent
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_8a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisEigen
import Theorems.hex_01.hex_2e.Thm_GlobalTheory_LieEigen_exists_eigenvectors
import Theorems.hex_35.hex_e3.Thm_GlobalTheory_LieEigen_exists_basis_of_isUnit
import Theorems.hex_bb.hex_44.Thm_GlobalTheory_LieEigen_prodPts_smul
import Theorems.hex_dc.hex_b4.Thm_GlobalTheory_LieEigen_isLieBasis_prodPts
import Theorems.hex_6c.hex_b4.Thm_GlobalTheory_LieEigen_exists_action
import Theorems.hex_d6.hex_db.Thm_GlobalTheory_LieEigen_action_baseChange
import Theorems.hex_a8.hex_96.Thm_GlobalTheory_LieEigen_finrank_of_lieMult
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_0f.hex_48.Thm_GlobalTheory_EigenSplit_isSplitting_complex
import Theorems.hex_f3.hex_91.Thm_GlobalTheory_EigenSplit_isSplitting_of_isDomain
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_44.hex_dd.Thm_GlobalTheory_exists_isLieBasis_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open LieEigen
namespace GlobalTheory
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (c : Coeff l) (g : ℕ) (ty : Fin g → (E →+* ℂ)), IsTypeFn H D.p D.q ty → ∀ (R : Type) [CommRing R] (j : c.F →+* R) (o : Obj D l (baseKA l) (spMap j ≫ spMap (IntermediateField.inclusion c.le).toRingHom)) (n : ℕ) (v₀ : Fin n → (epsR R ⟶ o.t.G)), IsLieBasis v₀ → ∀ p : PrimeSpectrum R, ∃ r ∉ p.asIdeal, ∀ (t' : SAB H (Sp (Localization.Away r))), Nonempty (SABMap t' o.t (spMap (algebraMap R (Localization.Away r)))) → ∃ v : Fin g → (epsR (Localization.Away r) ⟶ t'.G), (IsLieBasis v ∧ ∀ i a, (v i ≫ t'.act.act a).left = spMap (epsScaleR (algebraMap R (Localization.Away r) (j ⟨ty i (a : E), c.conj (ty i) a⟩))) ≫ (v i).left) := by
  intro E _ _ _ H D l c g ty hty R _ j o n v₀ hv₀ p
  let σ₀ : (E →+* ℂ) → 𝓞 E →+* c.F := fun τ =>
    (τ.codRestrict c.F.toSubfield (c.conj τ)).comp (algebraMap (𝓞 E) E)
  have hσ₀ : Function.Injective σ₀ := fun τ τ' h =>
    (EigenSplit.isSplitting_complex E).injective
      (RingHom.ext fun a => congrArg Subtype.val (RingHom.congr_fun h a))
  have hσ : EigenSplit.IsSplitting fun τ => j.comp (σ₀ τ) :=
    EigenSplit.isSplitting_of_isDomain hσ₀ (NumberField.Embeddings.card E ℂ) j (by
      simpa using (EigenSplit.isUnit_discr_of_charZero (E := E) c.F).map j)
  obtain ⟨ρ, hρ⟩ := exists_action hv₀ o.t.act
  let k := AlgebraicClosure p.asIdeal.ResidueField
  let f : R →+* k := (algebraMap p.asIdeal.ResidueField k).comp (algebraMap R _)
  have := (IsSemiAbelian.pullback (spMap f) o.t.G o.t.semi).comm
  have hk := isGrpPullback_pullback o.t.G (spMap f)
  obtain ⟨vk, hvk, hvk'⟩ := exists_isLieBasis_baseChange R k f _ _ _ hk o.t.semi.smooth n v₀ hv₀
  let actk := OAct.pullback (spMap f) o.t.G o.t.act
  have hak : ∀ a, (actk.act a).left ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (o.t.act.act a).left :=
    fun a => pullback.lift_fst _ _ _
  obtain ⟨ρk, hρk⟩ := exists_action hvk actk
  obtain ⟨hdet, -⟩ := o.geom k (spMap f)
    ((f.comp j).comp (IntermediateField.inclusion c.le).toRingHom)
    (((congrArg (spMap f ≫ ·) (Spec.map_comp _ _).symm).trans (Spec.map_comp _ _).symm))
  have hrt : ∀ τ : E →+* ℂ, f.comp (j.comp (σ₀ τ)) H.rt =
      (f.comp j).comp (IntermediateField.inclusion c.le).toRingHom (baseKA l).ρ ↔
        τ (H.rt : E) = H.rt0 := fun τ =>
    (f.comp j).injective.eq_iff.trans Subtype.ext_iff
  obtain ⟨x, hx, b, hb⟩ := exists_eigenvectors hσ ρ f ρk
    (action_baseChange hk hvk hvk' hak hρ hρk) ty fun τ => by
      by_cases h : τ (H.rt : E) = H.rt0
      · rw [(hty τ).1 h]
        exact finrank_of_lieMult hk hvk hak hρk ((hdet _).1 ((hrt τ).2 h))
      · rw [(hty τ).2 h]
        exact finrank_of_lieMult hk hvk hak hρk ((hdet _).2 (mt (hrt τ).1 h))
  obtain ⟨r, hr, H⟩ := exists_basis_of_isUnit f x b hb
  refine ⟨r, fun h => hr ?_, fun t' ⟨m⟩ => ?_⟩
  · rw [RingHom.comp_apply, Ideal.algebraMap_residueField_eq_zero.2 h, map_zero]
  obtain ⟨b', hb'⟩ := H _ (algebraMap R (Localization.Away r))
    (IsLocalization.Away.algebraMap_isUnit r)
  obtain ⟨v', hv', e'⟩ := exists_isLieBasis_baseChange R _ _ _ _ _ m.cart o.t.semi.smooth n v₀ hv₀
  obtain ⟨ρ', hρ'⟩ := exists_action hv' t'.act
  refine ⟨_, isLieBasis_prodPts hv' b', fun i a => ?_⟩
  rw [← hρ', hb', ← action_baseChange m.cart hv' e' m.act hρ hρ',
    EigenSplit.mem_eigenSub.1 (hx i) a]
  refine Eq.trans ?_ (congrArg (fun z => z.left) (prodPts_smul (v := v') _ _))
  congr 2
  funext s
  exact map_mul _ _ _
end GlobalTheory
