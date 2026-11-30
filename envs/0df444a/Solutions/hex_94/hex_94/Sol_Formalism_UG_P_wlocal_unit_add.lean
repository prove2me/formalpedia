-- Prove2me | solution 1 for Formalism.UG.P.wlocal_unit_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T11:40:56.481968+00:00
-- url     : https://prove2.me/submissions/5e60be59-7195-40e0-bf13-dd3956918de8

import Definitions.hex_2a.hex_90.Def_Formalism_SatakeDualWeyl_StatementW
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.UG Formalism.UG.P
open Formalism.GradedWeylDivisibility
variable {R : Type} [CommRing R]
variable [IsLocalRing R]
namespace Formalism.UG.P
theorem _root_.solution {a b : R} (ha : ¬IsUnit a) (hb : IsUnit b) : IsUnit (a + b) := by
  by_contra h
  have h1 : (a + b) + (-a) ∈ nonunits R :=
    IsLocalRing.nonunits_add (mem_nonunits_iff.mpr h)
      (mem_nonunits_iff.mpr fun hu => ha (by simpa using hu.neg))
  have h2 : (a + b) + (-a) = b := by ring
  rw [h2] at h1
  exact mem_nonunits_iff.mp h1 hb
end Formalism.UG.P
