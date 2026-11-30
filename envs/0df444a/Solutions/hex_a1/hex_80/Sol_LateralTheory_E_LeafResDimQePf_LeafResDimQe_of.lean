-- Prove2me | solution 1 for LateralTheory.E.LeafResDimQePf.LeafResDimQe_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:12:42.730315+00:00
-- url     : https://prove2.me/submissions/0eb7ffc1-a76d-426b-8475-529fc1b5b4a0

import Definitions.hex_f7.hex_81.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfY
import Definitions.hex_2d.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_LeafResDimQePf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafResDimQePf
open LateralTheory.E.LeafCoordsPointResPf
open scoped TensorProduct
namespace LateralTheory.E.LeafResDimQePf
theorem _root_.solution : LeafResDimQe := by
  intro d e A B _ _ _ I hB hBI P _ hIP
  set K := P.ResidueField
  have hI : ∀ a ∈ I, algebraMap B K a = 0 := fun a ha => by
    rw [Ideal.algebraMap_residueField_eq_zero]; exact hIP ha
  letI : Algebra (B ⧸ I) K := (Ideal.Quotient.lift I (algebraMap B K) hI).toAlgebra
  have : IsScalarTower B (B ⧸ I) K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (fun h => Ideal.IsPrime.ne_top ‹P.IsPrime› (eq_top_iff.mpr (h ▸ hIP)))
  have := hBI
  have := hBI.isStandardSmooth
  have hr := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := A) (S := B ⧸ I) e
  have hf : Module.finrank (B ⧸ I) Ω[(B ⧸ I)⁄A] = e := Module.finrank_eq_of_rank_eq hr
  have : TensorProduct.CompatibleSMul B (B ⧸ I) K Ω[(B ⧸ I)⁄A] := ⟨fun r m n => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r
    have h1 : (Ideal.Quotient.mk I b) • m = b • m := (algebraMap_smul (B ⧸ I) b m)
    have h2 : (Ideal.Quotient.mk I b) • n = b • n := (algebraMap_smul (B ⧸ I) b n)
    rw [h1, h2, TensorProduct.smul_tmul]⟩
  rw [← (TensorProduct.equivOfCompatibleSMul B (B ⧸ I) K K Ω[(B ⧸ I)⁄A]).finrank_eq,
    Module.finrank_baseChange, hf]
end LateralTheory.E.LeafResDimQePf
