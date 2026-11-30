-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.affinePoint_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:18:35.031799+00:00
-- url     : https://prove2.me/submissions/151cca68-8889-42ca-ba9b-0c1e7aaf8a25

import Mathlib
import Definitions.hex_e0.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicGerm
import Definitions.hex_71.hex_5e.Def_GroundTheory_GlobalFields_ComplexMultiplication_UniformizationGroup
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Definitions.hex_d9.hex_bb.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicPoints
import Theorems.hex_74.hex_b5.Thm_GroundTheory_Global_Elliptic_add_some_germ
import Theorems.hex_11.hex_af.Thm_GroundTheory_Global_Elliptic_equation_weierstrassP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable (L : PeriodPair)
namespace GroundTheory.Global.Elliptic
theorem _root_.solution {t₁ s₁ t₂ s₂ : ℂ} (h₁ : t₁ ≠ 0) (h₂ : t₂ ≠ 0) (h₃ : t₁ + t₂ ≠ 0)
    (hx : (germ fun z ↦ ℘[L] (t₁ * z + s₁)) ≠ germ fun z ↦ ℘[L] (t₂ * z + s₂)) :
    affinePoint L t₁ s₁ h₁ + affinePoint L t₂ s₂ h₂ = affinePoint L (t₁ + t₂) (s₁ + s₂) h₃ := by
  apply add_some_germ (meromorphic_weierstrassP_affine L _ _)
    (meromorphic_derivWeierstrassP_half_affine L _ _) (meromorphic_weierstrassP_affine L _ _)
    (meromorphic_derivWeierstrassP_half_affine L _ _) (meromorphic_weierstrassP_affine L _ _)
    (meromorphic_derivWeierstrassP_half_affine L _ _) hx
  filter_upwards [eventually_affine (eventually_notMem_lattice L) h₁ s₁,
    eventually_affine (eventually_notMem_lattice L) h₂ s₂,
    eventually_affine (eventually_notMem_lattice L) h₃ (s₁ + s₂)] with z hz1 hz2 hz3
  have e : t₁ * z + s₁ + (t₂ * z + s₂) = (t₁ + t₂) * z + (s₁ + s₂) := by ring
  refine ⟨equation_iff_nonsingular.1 (equation_weierstrassP L hz1),
    equation_iff_nonsingular.1 (equation_weierstrassP L hz2),
    equation_iff_nonsingular.1 (equation_weierstrassP L hz3), ?_⟩
  have h := toPoint_add (L := L) (t₁ * z + s₁) (t₂ * z + s₂)
  rw [toPoint_of_notMem hz1, toPoint_of_notMem hz2, e, toPoint_of_notMem hz3] at h
  exact h.symm
end GroundTheory.Global.Elliptic
