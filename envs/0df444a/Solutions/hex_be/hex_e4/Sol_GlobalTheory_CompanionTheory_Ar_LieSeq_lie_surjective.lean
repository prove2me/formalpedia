-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieSeq.lie_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:06:04.17417+00:00
-- url     : https://prove2.me/submissions/b3663e4d-3e45-4670-ad21-8c5c5a76be96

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
import Theorems.hex_ae.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_LieSeq_exists_dual_lift
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieSeq
variable {k : Type} [Field k] {G B K : Over (Sp k)} [GrpObj G] [GrpObj B] [GrpObj K]
namespace GlobalTheory.CompanionTheory.Ar.LieSeq
theorem _root_.solution (q : G ⟶ B) [IsMonHom q] (hs : Smooth q.left)
    {LG LB : Type} [AddCommGroup LG] [Module k LG] [AddCommGroup LB] [Module k LB]
    (MG : LieModel G (𝟙 _) LG) (MB : LieModel B (𝟙 _) LB)
    (dq : LG →ₗ[k] LB) (hdq : ∀ e, MB.pt (dq e) = MG.pt e ≫ q) : Function.Surjective dq := by
  intro w
  have h0 : (1 : Over.mk (𝟙 (Sp k)) ⟶ G) ≫ q = 1 := MonObj.one_comp _
  obtain ⟨v, hv1, hv2⟩ := exists_dual_lift q.left (1 : Over.mk (𝟙 (Sp k)) ⟶ G).left (MB.pt w).left (by
    have := MB.tan w
    unfold IsTanAt at this
    rw [this, ← h0]; rfl)
  have hb : v ≫ G.hom = (epsAt (𝟙 (Sp k))).hom := by
    have e1 := Over.w q
    have e2 := Over.w (MB.pt w)
    rw [← e1, ← Category.assoc, hv2]
    exact e2
  let vv : epsAt (𝟙 (Sp k)) ⟶ G := Over.homMk v hb
  obtain ⟨e, he⟩ := MG.onto vv hv1
  refine ⟨e, MB.inj ?_⟩
  rw [hdq, he]
  exact Over.OverMorphism.ext hv2
end GlobalTheory.CompanionTheory.Ar.LieSeq
