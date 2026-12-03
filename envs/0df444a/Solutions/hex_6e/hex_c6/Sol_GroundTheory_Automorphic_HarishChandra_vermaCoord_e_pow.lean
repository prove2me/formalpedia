-- Prove2me | solution 1 for GroundTheory.Automorphic.HarishChandra.vermaCoord_e_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:28:59.114149+00:00
-- url     : https://prove2.me/submissions/6e69870f-0884-41fa-8fdc-52fd2770bef0

import Mathlib
import Definitions.hex_0f.hex_cd.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_Projection
import Definitions.hex_c7.hex_b4.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_VermaCoordEqZeroOfMemNPlusU
import Theorems.hex_4a.hex_3e.Thm_GroundTheory_Automorphic_HarishChandra_vermaCoord_canon_of_not
import Theorems.hex_cb.hex_fd.Thm_GroundTheory_Automorphic_HarishChandra_canon_single
import Theorems.hex_80.hex_af.Thm_GroundTheory_Automorphic_HarishChandra_canon_zero
import Theorems.hex_42.hex_0c.Thm_GroundTheory_Automorphic_HarishChandra_diagExp_apply
import Theorems.hex_90.hex_86.Thm_GroundTheory_Automorphic_HarishChandra_expand_zero
import Theorems.hex_1c.hex_4b.Thm_GroundTheory_Automorphic_HarishChandra_hcEmb_X
import Theorems.hex_56.hex_36.Thm_GroundTheory_Automorphic_HarishChandra_hcProj0_apply
import Theorems.hex_5c.hex_ab.Thm_GroundTheory_Automorphic_HarishChandra_iterPd_cons
import Theorems.hex_e4.hex_c7.Thm_GroundTheory_Automorphic_HarishChandra_iterPd_nil
import Theorems.hex_b3.hex_29.Thm_GroundTheory_Automorphic_HarishChandra_not_lower_of_diag
import Theorems.hex_4f.hex_2b.Thm_GroundTheory_Automorphic_HarishChandra_not_lower_of_upper
import Theorems.hex_eb.hex_ae.Thm_GroundTheory_Automorphic_HarishChandra_pbw_apply
import Theorems.hex_55.hex_96.Thm_GroundTheory_Automorphic_HarishChandra_word_append
import Theorems.hex_b2.hex_31.Thm_GroundTheory_Automorphic_HarishChandra_word_cons
import Theorems.hex_20.hex_57.Thm_GroundTheory_Automorphic_HarishChandra_word_nil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.HarishChandra.canon_zero
attribute [local simp] GroundTheory.Automorphic.HarishChandra.diagExp_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.expand_zero
attribute [local simp] GroundTheory.Automorphic.HarishChandra.hcEmb_X
attribute [local simp] GroundTheory.Automorphic.HarishChandra.hcProj0_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.iterPd_cons
attribute [local simp] GroundTheory.Automorphic.HarishChandra.iterPd_nil
attribute [local simp] GroundTheory.Automorphic.HarishChandra.pbw_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_append
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_cons
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_nil



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
open MvPolynomial
variable {n : ℕ}
namespace GroundTheory.Automorphic.HarishChandra
theorem _root_.solution (lam : Fin n → ℂ) {a : Fin n × Fin n} (ha : IsLower a) (m : ℕ) :
    vermaCoord lam (e a ^ m) = Finsupp.single (Finsupp.single a m) 1 := by
  have hnu : ¬ HasUpper (Finsupp.single a m) := by
    rintro ⟨b, hb, hne⟩
    have hba : b = a := by by_contra h; exact hne (by simp [Finsupp.single_apply, Ne.symm h])
    exact not_lower_of_upper hb (hba ▸ ha)
  have hlow : lowPart (Finsupp.single a m) = Finsupp.single a m := by
    ext b
    simp only [lowPart, Finsupp.filter_apply]
    split_ifs with hb
    · rfl
    · have : b ≠ a := fun h => hb (h ▸ ha)
      simp [Finsupp.single_apply, Ne.symm this]
  have hdiag : diagExp (Finsupp.single a m) = 0 := by
    ext i
    have : (i, i) ≠ a := fun h => not_lower_of_diag (a := (i, i)) rfl (h ▸ ha)
    simp [Finsupp.single_apply, Ne.symm this]
  rw [← canon_single, vermaCoord_canon_of_not lam hnu, hlow, hdiag]
  simp
end GroundTheory.Automorphic.HarishChandra
