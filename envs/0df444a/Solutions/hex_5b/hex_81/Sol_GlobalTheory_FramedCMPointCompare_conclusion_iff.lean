-- Prove2me | solution 1 for GlobalTheory.FramedCMPointCompare.conclusion_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:16:43.852338+00:00
-- url     : https://prove2.me/submissions/8270f7d3-a401-4e35-9cea-ed8f1d215d33

import Mathlib
import Definitions.hex_d0.hex_99.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LamPtClauses
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_ef.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_EvidentLattices_LatticeLetterSources
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RigidifiedSectionCorrespondenceExistsUniqueNonva
import Definitions.hex_d0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeEqSpanHostIdealSmul
import Definitions.hex_a2.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ClausesIffExistsUnique
import Theorems.hex_8b.hex_2e.Thm_GlobalTheory_FramedCMPointCompare_clauses_iff
import Theorems.hex_40.hex_83.Thm_GlobalTheory_FramedCMPointCompare_clauses_iff_existsUnique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.abelian₂ Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.FD (Data DataX Frame LamBasis fdeg)
open GlobalTheory.SecTransport GlobalTheory.SecTieEx
open GlobalTheory GlobalTheory.FramedCMPointCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Level H} {c : Coeff l}
variable {D : D7}
namespace GlobalTheory.FramedCMPointCompare
theorem _root_.solution (T : Core D) (j : ℕ) (La : ℝ) (k : (T.U j T.σ₀).Comp) (x₀ : ((T.U j T.σ₀).X k).dom) :
    letI := T.Q.H.starRing
    (∃ (o : LamObj T.Q.c (T.Q.Dw j).p (T.Q.Dw j).q) (L : LamLetters o) (σ₁ : o.K₁ →ₐ[T.Q.c.F] CAt T.σ₀)
      (y : FrPt (T.Q.Xo j) T.Q.c o.K₁) (eY : o.xB.P.A ≅ Over.mk (gxSnd y.x)),
      LamPtClauses T j La k x₀ o L σ₁ y eY) ↔
    ∃ (o : IndefiniteRowSideFullHecke.LatticeLetterSources.CMObj (T.Q.Dw j) T.Q.c) (L : IndefiniteRowSideFullHecke.LatticeLetterSources.LamLetters o) (σ₁ : o.K₁ →+* ℂ)
      (y : FrPt (T.Q.Xo j) T.Q.c o.K₁) (eY : o.xB.P.A.left ⟶ (T.Q.Xo j).univ.t.G.left),
      IndefiniteRowSideFullHecke.LatticeLetterSources.LamPtClauses (T.U j T.σ₀) k x₀ La o L σ₁ y eY := by
  letI := T.Q.H.starRing
  constructor
  · rintro ⟨o, L, σ₁, y, eY, h⟩
    exact ⟨o, _, _, y, _, (clauses_iff T j La k x₀ o L σ₁ y eY).1 h⟩
  · rintro ⟨o, L, σ, y, ψ, h⟩
    obtain ⟨p, ⟨-, -, h'⟩, -⟩ := (clauses_iff_existsUnique T j La k x₀ o L σ y ψ).1 h
    exact ⟨o, _, p.1, y, p.2, h'⟩
end GlobalTheory.FramedCMPointCompare
