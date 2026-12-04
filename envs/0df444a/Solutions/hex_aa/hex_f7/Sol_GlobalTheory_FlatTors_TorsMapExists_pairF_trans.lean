-- Prove2me | solution 1 for GlobalTheory.FlatTors.TorsMapExists.pairF_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:33:31.517487+00:00
-- url     : https://prove2.me/submissions/7c5f7cde-4bab-40e0-bfb5-ab00b053f28d

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_f0.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionPairRepresentativeStatement
import Definitions.hex_9a.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionHomImageStatement
import Definitions.hex_54.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsTorsMap
import Theorems.hex_8b.hex_e1.Thm_GlobalTheory_FlatTors_TorsMapExists_isPullF_trans
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
open GlobalTheory GlobalTheory.FlatTors GlobalTheory.FlatTors.TorsMapExists
open ReciprocityTheory.ChartRestriction.G.DVR
namespace GlobalTheory.FlatTors.TorsMapExists
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {W : (Sp R).Opens} {ψW : PsiOn D W} {k : ℕ}
    {F : Type} [Field F] [Algebra (FractionRing R) F]
    {T T' : Over W.toScheme} {a : T' ⟶ T} {x : Sp F ⟶ T'.left} {p : QkPtW D W ψW k T} {p' : QkPtW D W ψW k T'}
    {q : QkPt D F k} (h : QkPtW.IsPull a p p') (h' : QkPtW.IsPullF F x p' q) :
    QkPtW.IsPullF F (x ≫ a.left) p q := by
  have h₁ : q.y = p.y := Eq.trans h'.1 h.1
  have h₂ := isPullF_trans (T := overW W T) (T' := overW W T') (a := a.left) (b := x)
    (g := p.g) (g' := p'.g) (g'' := q.g) h.2 h'.2
  exact ⟨h₁, h₂⟩
end GlobalTheory.FlatTors.TorsMapExists
