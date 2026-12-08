-- Prove2me | solution 3 for LateralTheory.E.ChasePf.inf2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:51:05.644097+00:00
-- url     : https://prove2.me/submissions/4efa73df-4aac-4b96-93f6-9f226e3f2f3e

import Definitions.hex_9f.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_DiagramChase
import Definitions.hex_c1.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_ChasePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ContPf LateralTheory.E.StepSPf
open LateralTheory LateralTheory.E LateralTheory.E.ChasePf
theorem solution {Y Y' Z : Scheme.{0}} (φ : Y ⟶ Y') (ψ : Y' ⟶ Z) (A B : Z.Opens) :
    φ ⁻¹ᵁ (ψ ⁻¹ᵁ (A ⊓ B)) = φ ⁻¹ᵁ (ψ ⁻¹ᵁ A) ⊓ φ ⁻¹ᵁ (ψ ⁻¹ᵁ B) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
