-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieSeq.germ_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:11:43.387204+00:00
-- url     : https://prove2.me/submissions/2b4af7a4-337d-468c-9e5a-603357ec2a67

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
import Theorems.hex_77.hex_b1.Thm_GlobalTheory_CompanionTheory_Ar_LieSeq_isCombAtG_lie
import Theorems.hex_d5.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibreCurve_HasDeg_unique
import Theorems.hex_58.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_unique
import Theorems.hex_20.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_Flat_SameVec_unique
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X : Scheme.{0}}
variable [StarRing (𝓞 E)]
namespace GlobalTheory.CompanionTheory.Ar.LieSeq
theorem _root_.solution {t : SAB H X} {S : Type} [CommRing S] {x : Sp S ⟶ X} {d : ℕ} (g : GermAt t x d)
    {V : Type} [AddCommGroup V] [Module S V] (M : LieModel t.G x V) (e : V ≃ₗ[S] (Fin d → S))
    (he : ∀ v, Formalism.L2.Pj.IsCombAtG t x g.tg (e v) (M.pt v).left) (l : Fin d) :
    (M.pt (e.symm (Pi.single l 1))).left = g.tg l := by
  have tan : ∀ l, ∃ b : V, (M.pt b).left = g.tg l := fun l => by
    have ht := g.tan l
    obtain ⟨b, hb⟩ := M.onto (Over.homMk (g.tg l) ht.1) ht.2
    exact ⟨b, congrArg (fun u => u.left) hb⟩
  choose b hb using tan
  have hg : (fun l => (M.pt (b l)).left) = g.tg := funext hb
  have h1 : Formalism.L2.Pj.IsCombAtG t x g.tg (Pi.single l 1) (M.pt (b l)).left := by
    have := isCombAtG_lie M b (Pi.single l 1)
    rw [hg] at this
    have e2 : ∑ i, (Pi.single l (1 : S) : Fin d → S) i • b i = b l := by
      simp [Pi.single_apply, ite_smul]
    rwa [e2] at this
  have h2 := he (b l)
  have h3 := (g.basis (M.pt (b l)).left (by rw [hb]; exact g.tan l)).unique h1 h2
  rw [h3, LinearEquiv.symm_apply_apply, hb]
end GlobalTheory.CompanionTheory.Ar.LieSeq
