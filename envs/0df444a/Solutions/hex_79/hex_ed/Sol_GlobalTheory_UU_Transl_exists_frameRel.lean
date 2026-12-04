-- Prove2me | solution 1 for GlobalTheory.UU.Transl.exists_frameRel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:29:05.00589+00:00
-- url     : https://prove2.me/submissions/fa096092-53a1-49b3-ae48-185e94603bbb

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusCoordAdd
import Definitions.hex_2e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniquePullB
import Definitions.hex_5b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpFLinear
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitLevels
import Definitions.hex_9d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ThetaGrpActIterateEqOfPowEqOne
import Definitions.hex_7d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenOfIso
import Definitions.hex_9d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLevelPoint
import Definitions.hex_68.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfWeightSum
import Definitions.hex_f1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CombBijective
import Definitions.hex_5c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FourierJacobiExpansionOverFieldInjective
import Definitions.hex_ec.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionTranslationActsOnExpansions
import Theorems.hex_1a.hex_f2.Thm_GlobalTheory_UU_Transl_reduction_one
import Theorems.hex_ba.hex_cf.Thm_GlobalTheory_UU_Transl_exists_frames
import Theorems.hex_95.hex_39.Thm_GlobalTheory_FormalPoint_exists_factor_level
import Theorems.hex_3a.hex_6b.Thm_GlobalTheory_FormalPoint_reduction_fstG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.Transl
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
  {U : PreU I D A G} {S : Type} [CommRing S] {φ : R →+* S} [IsLocalRing S]
open ReciprocityTheory.ChartRestriction.G.DVR FormalPoint
namespace GlobalTheory.UU.Transl
theorem _root_.solution [IsAdicComplete (I.map φ) S] {x : Over.mk (spMap φ) ⟶ G} {g : GtPt D (Over.mk (spMap φ))}
    (hr : U.Red x g) (N : ℕ) : ∃ f w, f.IsGen ∧ w.IsGen ∧ FrameRel U x g.b N f w := by
  obtain ⟨f, w, hf, hw, v⟩ := exists_frames (U := U) (φ := φ) ![1, x]
    ![(1 : Over.mk (spMap φ) ⟶ G).left, x.left] ![(1 : Over.mk (spMap φ) ⟶ D.P.A).left, g.b.left]
    ![(N : ℤ), -(N : ℤ)] (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    (fun e => Fin.forall_fin_two.2 ⟨reduction_one e, (hr e _ _ _ (reduction_fstG I x e)).1⟩)
  refine ⟨f, w, hf, hw, fun e Z r o a ho ha z JG J hJG hJ => ?_⟩
  have c : r ≫ (Over.mk (spMap φ)).hom = (a ≫ (thickObj R I e G).hom) ≫ thick R I e := by
    rw [← Over.w x, ← Category.assoc, ← ha, Category.assoc, Over.w (fstG I e G), Category.assoc]; rfl
  obtain ⟨l, hl⟩ := exists_factor_level I φ r _ c
  have e₁ : ∀ (q : Over.mk (spMap φ) ⟶ G) (b : Z ⟶ (thickObj R I e G).left), b ≫ (fstG I e G).left = r ≫ q.left →
      b = l ≫ reduction I q e := fun q b hb => by
    rw [← cancel_mono (fstG I e G).left, Category.assoc, reduction_fstG, hb, ← hl]
    exact Category.assoc _ _ _
  have k := v e Z l z JG J hJG hJ
  rw [Fin.prod_univ_two, hl] at k
  have k' : val w r z J = wv U e z JG J (l ≫ reduction I 1 e) ^ (N : ℤ) *
      wv U e z JG J (l ≫ reduction I x e) ^ (-(N : ℤ)) * val f r z JG := k
  rw [k', ← e₁ _ _ ho, ← e₁ _ _ ha, zpow_neg, zpow_natCast, zpow_natCast, mul_right_comm, inv_mul_cancel_right]
end GlobalTheory.UU.Transl
