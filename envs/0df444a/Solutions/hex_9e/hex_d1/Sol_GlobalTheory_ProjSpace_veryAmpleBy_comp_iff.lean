-- Prove2me | solution 1 for GlobalTheory.ProjSpace.veryAmpleBy_comp_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:43:00.801331+00:00
-- url     : https://prove2.me/submissions/2edf857c-be6e-4e9d-8902-c378190b4edc

import Mathlib
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_75.hex_8d.Thm_GlobalTheory_QCoh_Qcqs_baseRingHom_top
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB res pullU)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus PolAV RelAmple VeryAmpleAt powOver)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG LBIso IsProjOver)
open ReciprocityTheory.ChartRestriction.G.DVR.SecOps (secScale)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.AbLaw
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {M : ℕ} {Y Z : Scheme.{0}} {L L' : LB Y}
namespace GlobalTheory.ProjSpace
theorem _root_.solution {T : Scheme.{0}} (q : Y ⟶ T) (e : T ⟶ Sp R) [IsIso e] (s : Fin (M + 1) → L.Sec) :
    VeryAmpleBy (q ≫ e) L s ↔
      (⨆ i, nonzeroLocus (s i) = ⊤) ∧ ∀ i, IsAffineOpen (nonzeroLocus (s i)) ∧
        ∃ r : Fin (M + 1) → Γ(Y, nonzeroLocus (s i)),
          (∀ j k, resG _ (inf_le_right : nonzeroLocus (s i) ⊓ L.U k ≤ L.U k) ((s j).f k) =
            resG _ inf_le_left (r j) * resG _ inf_le_right ((s i).f k)) ∧
          Function.Surjective (eval₂Hom (q.appLE ⊤ (nonzeroLocus (s i)) le_top).hom r) := by
  refine and_congr_right fun _ => forall_congr' fun i => and_congr_right fun _ =>
    exists_congr fun r => and_congr_right fun _ => ?_
  have h : eval₂Hom (cst (q ≫ e) (nonzeroLocus (s i))) r =
      (eval₂Hom (q.appLE ⊤ (nonzeroLocus (s i)) le_top).hom r).comp
        (MvPolynomial.map (baseRingHom e ⊤).hom) := by
    refine ringHom_ext (fun a => ?_) (fun j => by simp)
    rw [RingHom.comp_apply, map_C, eval₂Hom_C, eval₂Hom_C]
    exact congrArg (fun ψ => ψ.hom a) (baseRingHom_appLE e q ⊤ (nonzeroLocus (s i)) le_top).symm
  have : IsIso (baseRingHom e ⊤) := by
    rw [baseRingHom_top]
    have : IsIso e.appTop := inferInstanceAs (IsIso (e.app ⊤))
    infer_instance
  rw [h, RingHom.coe_comp]
  exact Function.Surjective.of_comp_iff _
    (map_surjective _ (ConcreteCategory.bijective_of_isIso (baseRingHom e ⊤)).2)
end GlobalTheory.ProjSpace
