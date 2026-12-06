-- Prove2me | solution 1 for GlobalTheory.ThetaTraceTest.isThetaTrace_mulT_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:41:10.912696+00:00
-- url     : https://prove2.me/submissions/1765fd8f-1167-493f-a6bc-607457784fe7

import Mathlib
import Definitions.hex_3e.hex_09.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsPointedOfIsHkIsog
import Definitions.hex_10.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EmbeddingSectionsSpanGeometricFibre
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsThetaTraceMulTIff
import Theorems.hex_a5.hex_a9.Thm_GlobalTheory_EmbSpan_pt_pow_and_surjective
import Theorems.hex_43.hex_86.Thm_GlobalTheory_ThetaTrace_IsThetaTrace_sv_eq_of_mulT
import Theorems.hex_5a.hex_45.Thm_GlobalTheory_ThetaTrace_exists_isMulPull
import Theorems.hex_f2.hex_8d.Thm_GlobalTheory_ThetaTrace_isThetaTrace_mulT
import Theorems.hex_a6.hex_e1.Thm_GlobalTheory_ThetaTraceTest_sec_eq_of_surjective
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_ba.hex_02.Thm_GlobalTheory_isReduced_of_smooth_of_isReduced
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaTraceTest
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
theorem solution {p : ℕ} (hp : 1 ≤ p) {Ω : Type} [Field Ω] (x : Sp Ω ⟶ Xo.X)
    (s u : LB.Sec (PPx x)) :
    IsThetaTrace Xo.univ.t.G Xo.univ.t.PP (x := x) (x' := x) (mulT Xo.univ.t.G (Over.mk x) p).left p s u ↔ u = s := by
  have hL := abelianSchemeLaws_all.1
  constructor
  · intro h
    have := Xo.univ.t.semi.smooth
    have : Smooth (fst (Over.mk x) Xo.univ.t.G).left := by
      show Smooth (pullback.fst x Xo.univ.t.G.hom)
      infer_instance
    have : IsReduced (Over.mk x).left := inferInstanceAs (IsReduced (Sp Ω))
    have : IsReduced (Over.mk x ⊗ Xo.univ.t.G).left :=
      GlobalTheory.isReduced_of_smooth_of_isReduced (fst (Over.mk x) Xo.univ.t.G).left
    have : Surjective (mulT Xo.univ.t.G (Over.mk x) p).left :=
      (GlobalTheory.EmbSpan.pt_pow_and_surjective hL (UnivPol.pol Xo) x p hp).2
    refine sec_eq_of_surjective (L := Xo.univ.t.PP) (mulT Xo.univ.t.G (Over.mk x) p).left fun w J hJ => ?_
    have e := h.sv_eq_of_mulT hL.globalFns (UnivPol.pol Xo).isAb (𝟙 _) w hJ
    rwa [Category.id_comp] at e
  · rintro rfl
    obtain ⟨s₁, h⟩ := exists_isMulPull p u
    exact isThetaTrace_mulT h
