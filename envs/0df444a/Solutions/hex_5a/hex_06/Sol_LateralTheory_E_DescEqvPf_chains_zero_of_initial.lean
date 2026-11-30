-- Prove2me | solution 1 for LateralTheory.E.DescEqvPf.chains_zero_of_initial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:31:40.297856+00:00
-- url     : https://prove2.me/submissions/ce8dbe0a-f223-474f-b5fd-4e5a9f6e583e

import Definitions.hex_4a.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_ClsBiprodEqZero
import Definitions.hex_02.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_LeafCover2Of
import Definitions.hex_f3.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafKunEmptyPf
import Definitions.hex_82.hex_1d.Def_Development_EtaleCohomology_EtaleSheaves_DescEqvPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.DescEqvPf
variable {R : Type} [CommRing R]
namespace LateralTheory.E.DescEqvPf
theorem _root_.solution (E : Spc) (hE : IsInitial E) (p : ℤ) : IsZero (((chains R).obj E).X p) := by
  by_cases h : ∃ j : ℕ, ComplexShape.embeddingDownNat.f j = p
  · obtain ⟨j, hj⟩ := h
    have h1 : IsInitial (E.obj (op (SimplexCategory.mk j))) :=
      IsInitial.isInitialObj ((evaluation _ _).obj (op (SimplexCategory.mk j))) _ hE
    have h2 : IsInitial ((free R).obj (E.obj (op (SimplexCategory.mk j)))) := IsInitial.isInitialObj (free R) _ h1
    have hz : IsZero (((chainsN R).obj E).X j) := h2.isZero
    exact hz.of_iso (HomologicalComplex.extendXIso ((chainsN R).obj E) ComplexShape.embeddingDownNat hj)
  · push Not at h
    exact HomologicalComplex.isZero_extend_X ((chainsN R).obj E) ComplexShape.embeddingDownNat p h
end LateralTheory.E.DescEqvPf
