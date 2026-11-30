-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GrCech.res_fAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:34:37.894792+00:00
-- url     : https://prove2.me/submissions/e67d59d6-27ae-4066-b657-69be2a81d855

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_24.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistable
import Definitions.hex_4b.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemOfMk
import Theorems.hex_5b.hex_b4.Thm_GlobalTheory_CompanionTheory_GrCech_ev_rs
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GrCech
variable {O : Type} [CommRing O] {R : Type} [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ}
  {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
  {Q : ObjectProperty (Thick (nlFun γ p X q κ))} (hF : IsFil (sP Q) (sFil Q)) {W : X.Opens}
  (hQ : ∀ T, Q T → InU W T) (r : ℕ)
namespace GlobalTheory.CompanionTheory.GrCech
theorem _root_.solution {Q' : ObjectProperty (Thick (nlFun γ p X q κ))} (hF' : IsFil (sP Q') (sFil Q')) {W' : X.Opens}
    (hQ' : ∀ T, Q' T → InU W' T) (hW : W' ≤ W) (hle : Q' ≤ Q) (f : Γ(X, W)) (c : HU (grF (nlFun γ p X q κ) r) Q r) :
    (resU (grF (nlFun γ p X q κ) r) hle).pull r (fAct hF hQ r f c) =
      fAct hF' hQ' r (rs hW f) ((resU (grF (nlFun γ p X q κ) r) hle).pull r c) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  change Submodule.Quotient.mk ((resU (grF (nlFun γ p X q κ) r) hle).hom.mapZ r ((mulMor hF r (evLift hQ f) (evLift_nat hQ f)).hom.mapZ r z)) =
    Submodule.Quotient.mk ((mulMor hF' r (evLift hQ' (rs hW f)) (evLift_nat hQ' (rs hW f))).hom.mapZ r ((resU (grF (nlFun γ p X q κ) r) hle).hom.mapZ r z))
  congr 1
  refine Subtype.ext (funext fun s => ?_)
  refine Eq.symm (((mulT_congr hF' r (T := s.obj (Fin.last r)) (u := evLift hQ' (rs hW f) _) (v := evLift hQ f ((ObjectProperty.ιOfLE hle).obj (s.obj (Fin.last r)))) ?_ _)).trans ?_)
  · refine sub_mem_of_mk (T := (s.obj (Fin.last r)).obj) ?_
    rw [mk_evLift]
    exact (ev_rs hW _ (hQ _ (hle _ (s.obj (Fin.last r)).property)) _ _).trans (mk_evLift hQ f ((ObjectProperty.ιOfLE hle).obj (s.obj (Fin.last r)))).symm
  · rfl
end GlobalTheory.CompanionTheory.GrCech
