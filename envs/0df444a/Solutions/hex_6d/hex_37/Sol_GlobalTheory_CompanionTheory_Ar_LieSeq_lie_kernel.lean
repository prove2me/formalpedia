-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieSeq.lie_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:59:44.415976+00:00
-- url     : https://prove2.me/submissions/b255dcf0-f72b-41eb-8cd9-864ac348ed7a

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_40.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_QQuasiCompact
import Definitions.hex_0e.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermLieBasisStatement
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_ce.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFunctorialMap
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_91.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCocharacterLieModelStatement
import Definitions.hex_f0.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothQ
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_4c.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_Torus2GammaBijective
import Definitions.hex_df.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientLattice
import Theorems.hex_a5.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_LieSeq_pt_zero
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieSeq
variable {k : Type} [Field k] {G B K : Over (Sp k)} [GrpObj G] [GrpObj B] [GrpObj K]
namespace GlobalTheory.CompanionTheory.Ar.LieSeq
theorem _root_.solution (i : K ⟶ G) (q : G ⟶ B) [IsMonHom i] [IsMonHom q]
    (ker : IsPullback i (toUnit _) q (η : 𝟙_ _ ⟶ B))
    {LK LG LB : Type} [AddCommGroup LK] [Module k LK] [AddCommGroup LG] [Module k LG] [AddCommGroup LB] [Module k LB]
    (MK : LieModel K (𝟙 _) LK) (MG : LieModel G (𝟙 _) LG) (MB : LieModel B (𝟙 _) LB)
    (di : LK →ₗ[k] LG) (dq : LG →ₗ[k] LB) (hdi : ∀ e, MG.pt (di e) = MK.pt e ≫ i)
    (hdq : ∀ e, MB.pt (dq e) = MG.pt e ≫ q) :
    Function.Injective di ∧ ∀ w, dq w = 0 ↔ w ∈ LinearMap.range di := by
  have hinj : ∀ {T : Over (Sp k)} {a b : T ⟶ K}, a ≫ i = b ≫ i → a = b :=
    fun e => ker.hom_ext e (toUnit_unique _ _)
  refine ⟨fun u u' e => MK.inj (hinj (by rw [← hdi, ← hdi, e])), fun w => ⟨fun e => ?_, ?_⟩⟩
  · have e' : MG.pt w ≫ q = toUnit _ ≫ η := by
      rw [← hdq, e, pt_zero]; rfl
    let l := ker.lift (MG.pt w) (toUnit _) (by rw [e'])
    have hl : l ≫ i = MG.pt w := ker.lift_fst _ _ _
    have htan : IsTanAt K (𝟙 _) l := by
      let fs := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)
      have hw : fs ≫ l.left ≫ K.hom = 𝟙 (Sp k) := by
        have w := Over.w l
        simp only [Over.mk_hom] at w
        rw [w, Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        have : ((TrivSqZeroExt.fstHom k k k).toRingHom).comp (algebraMap k (DualNumber k)) = RingHom.id k := by
          ext r; simp
        rw [this]; simp
      let p : Over.mk (𝟙 (Sp k)) ⟶ K := Over.homMk (fs ≫ l.left) (by simpa using hw)
      have hp : p = 1 := by
        apply hinj
        rw [MonObj.one_comp]
        apply Over.OverMorphism.ext
        have := MG.tan w
        unfold IsTanAt at this
        rw [← hl] at this
        simpa [p, fs] using this
      exact congrArg (fun t => t.left) hp
    obtain ⟨u, hu⟩ := MK.onto l htan
    exact ⟨u, MG.inj (by rw [hdi, hu, hl])⟩
  · rintro ⟨u, rfl⟩
    apply MB.inj
    rw [hdq, hdi, Category.assoc, ker.w, pt_zero, ← Category.assoc, toUnit_unique (MK.pt u ≫ toUnit K) (toUnit _)]
    rfl
end GlobalTheory.CompanionTheory.Ar.LieSeq
