-- Prove2me | solution 1 for GlobalTheory.VDefo.LocAlg.red_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:15:09.996066+00:00
-- url     : https://prove2.me/submissions/aded4882-4dcf-40fe-97ab-f05407eb7942

import Mathlib
import Definitions.hex_6e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DieuUnifDiagNotSurjective
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBaseChangePtsBijective
import Definitions.hex_b3.hex_43.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LubinTateDeformation
import Definitions.hex_73.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TruncQuotSymmTruncTensor
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_PDivGroup_rigExtMap_id
import Theorems.hex_0a.hex_70.Thm_GlobalTheory_PDivGroup_rigExtMap_mk
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_id
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_mk



set_option autoImplicit false
noncomputable section
open CategoryTheory IsLocalRing
open scoped TensorProduct
open GlobalTheory GlobalTheory.VDefo
open GlobalTheory.VDiv GlobalTheory.PDiv
variable (O Or : Type) [CommRing O] [CommRing Or] [IsLocalRing Or] [Algebra O Or]
attribute [instance] LocAlg.ring LocAlg.isLocalRing LocAlg.algOr LocAlg.algO LocAlg.tower
  LocAlg.isLocalHom
open GlobalTheory.VDefo.LocAlg
variable {O Or}
namespace GlobalTheory.VDefo.LocAlg
theorem _root_.solution {A B : LocAlg O Or} (f : A ⟶ B) (a : A.A) : B.red (f.f a) = A.red a := by
  obtain ⟨r, hr⟩ := (A.bij.2 (residue A.A a))
  obtain ⟨r, rfl⟩ := residue_surjective r
  have h1 : a - algebraMap Or A.A r ∈ maximalIdeal A.A := by
    rw [← residue_eq_zero_iff, map_sub, ← hr, ResidueField.map_residue, sub_self]
  have h2 : f.f a - algebraMap Or B.A r ∈ maximalIdeal B.A := by
    rw [← AlgHom.commutes f.f r, ← map_sub]
    haveI := f.isLocal
    exact map_nonunit (f.f : A.A →+* B.A) _ h1
  have e : ∀ (C : LocAlg O Or) (x : C.A), x - algebraMap Or C.A r ∈ maximalIdeal C.A →
      C.red x = residue Or r := fun C x hx => by
    have := C.red_eq_zero hx
    rw [map_sub, sub_eq_zero] at this
    rw [this]
    simp only [red, FOM.resRed, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [RingEquiv.symm_apply_eq]
    simp [ResidueField.map_residue]
  rw [e B _ h2, e A _ h1]
end GlobalTheory.VDefo.LocAlg
