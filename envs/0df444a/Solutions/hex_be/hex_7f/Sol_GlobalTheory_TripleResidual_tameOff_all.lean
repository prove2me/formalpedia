-- Prove2me | solution 1 for GlobalTheory.TripleResidual.tameOff_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:29:01.148384+00:00
-- url     : https://prove2.me/submissions/f8b013f7-bf63-4a96-a4c0-ad2ef53896d1

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_58.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepthZeroLabelsOfLabelLaws
import Definitions.hex_c4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaTypePrimesOfAdmissible
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRepMatrixEqTopOfAbsIrreducible
import Definitions.hex_31.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntSubMem
import Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
import Definitions.hex_b9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCompatibleConjugationRepresentation
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapPrimeToPartFbar
import Definitions.hex_f5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanEqTopOfTraceEq
import Definitions.hex_3b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeneralAdmissibleOfIrreducibilityStmt
import Theorems.hex_bf.hex_39.Thm_GlobalTheory_TripleResidual_wildAt_conj
import Theorems.hex_48.hex_9e.Thm_GlobalTheory_TripleResidual_mem_ine_of_wildAt
import Theorems.hex_9c.hex_4c.Thm_GlobalTheory_TripleResidual_eq_one_of_wildAt
import Theorems.hex_55.hex_25.Thm_GlobalTheory_TripleResidual_TameOff_move
import Theorems.hex_04.hex_16.Thm_GlobalTheory_TameLabels_not_mem_of_ne
import Theorems.hex_c6.hex_9e.Thm_GlobalTheory_TwistDet_cConj_apply
import Theorems.hex_70.hex_64.Thm_GlobalTheory_TwistDet_cConj_cConj
import Theorems.hex_c0.hex_75.Thm_GlobalTheory_TwistDet_cConj_mem_ine
import Theorems.hex_07.hex_5f.Thm_GlobalTheory_TwistDet_isConjPl_symm
import Theorems.hex_e7.hex_cf.Thm_GlobalTheory_TwistDet_isPlaceOver_moveVal_cc
import Theorems.hex_7e.hex_28.Thm_GlobalTheory_TwistDet_mem_placesOver_conj
import Theorems.hex_82.hex_1c.Thm_GlobalTheory_TypePlaceCover_place_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TripleResidual
open NumberField IsDedekindDomain Polynomial Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.TameLabels GlobalTheory.AntiRamConj GlobalTheory.TwistDet
open GlobalTheory.TypeLeaf (WildOne FrobDense)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (OnW IsBaseChange IsGaloisRepOf IsReduction Zbar GaloisReps GalE toFb)
open scoped Pointwise
variable {D : D7} (Y : NTw D.R D.host D.what₂ D.LL0 D.nd)
namespace GlobalTheory.TripleResidual
theorem _root_.solution {l : ℕ} [Fact l.Prime] {k : Fin 2} (hl : l ≠ D.host.g k)
    {ρ : GalE D →* GL (Fin D.R.r) (Formalism.CyclotomicNorms.Fbar l)} {χ : GalE D →* (Formalism.CyclotomicNorms.Fbar l)ˣ}
    (ho : IsOpen (ρ.ker : Set (GalE D)))
    (hρ : ∀ v, ∀ s ∈ Ine (F := D.host.E) (D.nd.plOm.1 (D.naut.plGw k v)),
      ((ρ (cConj Y s) : GL _ _) : Matrix (Fin D.R.r) (Fin D.R.r) (Formalism.CyclotomicNorms.Fbar l)).charpoly =
        ((ρ s⁻¹ : GL _ _) : Matrix (Fin D.R.r) (Fin D.R.r) (Formalism.CyclotomicNorms.Fbar l)).charpoly)
    (hχ : ∀ v, ∀ s ∈ Ine (F := D.host.E) (D.nd.plOm.1 (D.naut.plGw k v)), χ (cConj Y s) = (χ s)⁻¹)
    (h : ∀ v, TameOff ρ χ (D.nd.plOm.1 (D.naut.plGw k v)))
    {w : PlE D.host} (hw : w ∈ placesOver D.host.E (D.host.g k)) {A : ValuationSubring D.nd.Om}
    (hA : IsPlaceOver A w) : TameOff ρ χ A := by
  obtain ⟨v, rfl | hv⟩ := GlobalTheory.TypePlaceCover.place_cover D k w hw
  · exact (h v).move (D.nd.plOm.2 _) hA
  have hB := isPlaceOver_moveVal_cc Y hv (D.nd.plOm.2 _)
  refine TameOff.move hB hA ?_
  obtain ⟨h1, s, hs, h2⟩ := h v
  refine ⟨fun u hu => ?_, cConj Y s⁻¹, cConj_mem_ine Y (Subgroup.inv_mem _ hs), ?_⟩
  · have h3 : WildAt (D.nd.plOm.1 (D.naut.plGw k v)) (cConj Y u) :=
      wildAt_conj Y.cc (fun y => by rw [← cConj_apply, cConj_cConj]) hu
    have h4 := hρ v _ (mem_ine_of_wildAt h3)
    rw [cConj_cConj, map_inv, h1 _ h3, inv_one, Units.val_one, Matrix.charpoly_one, Fintype.card_fin] at h4
    exact eq_one_of_wildAt hB (fun hm => not_mem_of_ne (v := v) (Fact.out : l.Prime) hl
      (mem_placesOver_conj (isConjPl_symm hv) hm)) ρ ho hu h4
  · rwa [hρ v _ (Subgroup.inv_mem _ hs), hχ v _ (Subgroup.inv_mem _ hs), inv_inv, map_inv, inv_inv]
end GlobalTheory.TripleResidual
