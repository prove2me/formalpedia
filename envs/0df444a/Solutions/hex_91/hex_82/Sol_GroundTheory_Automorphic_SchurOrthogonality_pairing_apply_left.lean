-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.pairing_apply_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T18:52:45.031531+00:00
-- url     : https://prove2.me/submissions/0c886155-8ad6-4c50-b01c-d8b20b58944b

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Theorems.hex_b1.hex_f1.Thm_GroundTheory_Automorphic_SchurOrthogonality_integral_out_mul
import Theorems.hex_11.hex_5d.Thm_GroundTheory_Automorphic_SchurOrthogonality_rep_apply_inv_apply
import Theorems.hex_e9.hex_77.Thm_GroundTheory_Automorphic_SchurOrthogonality_coeffProd_mul_mem
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.SchurOrthogonality
open MeasureTheory Topology Set Function ComplexConjugate
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (Z : Subgroup G) [Z.Normal] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  (ν : Measure (G ⧸ Z))
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {Z ν} {π : Representation ℂ G V} {σ : Representation ℂ G W}
  [ν.IsInvInvariant] (hπ : IsSquareIntegrable Z ν π) (hσ : IsSquareIntegrable Z ν σ)
  (hc : SameCentralCharacter Z π σ) (hπs : IsSmooth π) (hσs : IsSmooth σ)
omit [ν.IsInvInvariant]
include hc
namespace GroundTheory.Automorphic.SchurOrthogonality
theorem _root_.solution [ν.IsMulRightInvariant] (h : G) (v : V) (φ : Module.Dual ℂ V) (w : W)
    (ψ : smoothVectors (Representation.dual σ)) :
    pairing Z ν π σ (π h v) φ w ψ =
      pairing Z ν π σ v φ w ((contragredient σ h⁻¹ ψ : smoothVectors (Representation.dual σ)) :
        Module.Dual ℂ W) := by
  unfold pairing
  rw [← integral_out_mul (coeffProd_mul_mem hc v φ w _) h]
  congr 1
  funext q
  simp only [coeffProd, contragredient_apply_apply, inv_inv, mul_inv_rev, map_mul,
    Module.End.mul_apply, rep_apply_inv_apply]
end GroundTheory.Automorphic.SchurOrthogonality
