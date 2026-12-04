-- Prove2me | solution 1 for GlobalTheory.FramedCMPointCompare.clauses_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:33:26.614264+00:00
-- url     : https://prove2.me/submissions/23be4390-34ac-4da6-b449-5bbf78a82e8b

import Mathlib
import Definitions.hex_d0.hex_99.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LamPtClauses
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_ef.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_EvidentLattices_LatticeLetterSources
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RigidifiedSectionCorrespondenceExistsUniqueNonva
import Definitions.hex_d0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeEqSpanHostIdealSmul
import Definitions.hex_a2.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ClausesIffExistsUnique
import Theorems.hex_98.hex_fd.Thm_GlobalTheory_FramedCMPointCompare_isLetter_iff
import Theorems.hex_bd.hex_95.Thm_GlobalTheory_FramedCMPointCompare_isGood_iff
import Theorems.hex_69.hex_2e.Thm_GlobalTheory_FramedCMPointCompare_tie_iff
import Theorems.hex_6f.hex_4d.Thm_GlobalTheory_FramedCMPointCompare_fdeg_host
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
    ∀ (o : LamObj T.Q.c (T.Q.Dw j).p (T.Q.Dw j).q) (L : LamLetters o) (σ₁ : o.K₁ →ₐ[T.Q.c.F] CAt T.σ₀)
      (y : FrPt (T.Q.Xo j) T.Q.c o.K₁) (eY : o.xB.P.A ≅ Over.mk (gxSnd y.x)),
      LamPtClauses T j La k x₀ o L σ₁ y eY ↔
        IndefiniteRowSideFullHecke.LatticeLetterSources.LamPtClauses (T.U j T.σ₀) k x₀ La o (lettersEquiv o L) (embEquiv T.σ₀ o.K₁ σ₁).1 y
          (eY.hom.left ≫ gxFst y.x) := by
  letI := T.Q.H.starRing
  intro o L σ₁ y eY
  have hu : ∀ (τ : D.host.E →+* ℂ) (i : Fin ((T.Q.Dw j).mult τ)),
      (∃ (kk : Fin o.xB.P.g) (w : epsR o.K₁ ⟶ o.xB.P.A),
        (∃ (b : D.host.E →+* ℂ) (i' : Fin (L.m b)), b = τ ∧ (i' : ℕ) = i ∧ L.e ⟨b, i'⟩ = kk) ∧
        L.IsLetter kk w ∧ y.u τ i = (w ≫ eY.hom).left ≫ gxFst y.x) ↔
      ∃ (i' : Fin (L.m τ)) (w : epsR o.K₁ ⟶ o.xB.P.A), (i' : ℕ) = (i : ℕ) ∧
        (lettersEquiv o L).IsLetter (L.e ⟨τ, i'⟩) w ∧ w.left ≫ eY.hom.left ≫ gxFst y.x = y.u τ i := by
    intro τ i
    constructor
    · rintro ⟨_, w, ⟨b, i', rfl, hi, rfl⟩, h₁, h₂⟩
      exact ⟨i', w, hi, (isLetter_iff L _ w).1 h₁, (h₂.trans (Category.assoc _ _ _)).symm⟩
    · rintro ⟨i', w, hi, h₁, h₂⟩
      exact ⟨_, w, ⟨τ, i', rfl, hi, rfl⟩, (isLetter_iff L _ w).2 h₁, h₂.symm.trans (Category.assoc _ _ _).symm⟩
  constructor
  · rintro ⟨hG, hL, hm, hp, hpol, hl, hv, hx⟩
    exact ⟨fdeg_host D ▸ hG, (isGood_iff L).1 hL, hm, (embEquiv T.σ₀ o.K₁ σ₁).2, (tie_iff o y eY).1 ⟨hp, hpol, hl⟩,
      fun τ i => (hu τ i).1 (hv τ i), hx⟩
  · rintro ⟨hG, hL, hm, -, ht, hv, hx⟩
    obtain ⟨hp, hpol, hl⟩ := (tie_iff o y eY).2 ht
    exact ⟨fdeg_host D ▸ hG, (isGood_iff L).2 hL, hm, hp, hpol, hl, fun τ i => (hu τ i).2 (hv τ i), hx⟩
end GlobalTheory.FramedCMPointCompare
