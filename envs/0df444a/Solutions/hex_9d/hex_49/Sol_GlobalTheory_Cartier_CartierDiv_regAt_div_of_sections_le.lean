-- Prove2me | solution 1 for GlobalTheory.Cartier.CartierDiv.regAt_div_of_sections_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:38:23.694376+00:00
-- url     : https://prove2.me/submissions/bbf3da9e-9b1a-4482-99ae-aa9c16c7d0cf

import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsLocallyGeneratedAffineStatement
import Definitions.hex_a3.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorEqOfSectionsEq
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_a0.hex_fb.Thm_GlobalTheory_Cartier_CartierDiv_algebraMap_top
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1b.hex_f6.Thm_GlobalTheory_Cartier_unitAt_fnOf_iff
import Theorems.hex_69.hex_97.Thm_GlobalTheory_T_sections_locally_generated_affine
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv
namespace GlobalTheory.Cartier.CartierDiv
theorem _root_.solution {X : Scheme.{0}} [IsIntegral X] [IsAffine X] {D E : CartierDiv X}
    (hle : D.sections ≤ E.sections) {x : X} {g g' : X.functionFieldˣ}
    (hD : D.IsEqn x g) (hE : E.IsEqn x g') :
    RegAt x ((g' : X.functionField) / g) := by
  have h1 : RegAt x ((g : X.functionField)⁻¹ * g) := by
    rw [inv_mul_cancel₀ g.ne_zero]; exact (unitAt_one x).regAt
  obtain ⟨s, hs, hmem⟩ := GlobalTheory.T.sections_locally_generated_affine X D x g hD _ h1
  have hE' : E.RegularAt x (s • (g : X.functionField)⁻¹) := (mem_sections.1 (hle hmem)) x
  rw [hE.regularAt_iff, Algebra.smul_def, algebraMap_top] at hE'
  have hu : UnitAt x (fnOf ⊤ trivial s) := (unitAt_fnOf_iff (U := ⊤) (x := x) trivial trivial s).2 hs
  have e : (g' : X.functionField) / g =
      (fnOf ⊤ trivial s)⁻¹ * (fnOf ⊤ trivial s * (g : X.functionField)⁻¹ * g') := by
    have := hu.ne_zero
    field_simp
  rw [e]
  exact hu.inv.regAt.mul hE'
end GlobalTheory.Cartier.CartierDiv
