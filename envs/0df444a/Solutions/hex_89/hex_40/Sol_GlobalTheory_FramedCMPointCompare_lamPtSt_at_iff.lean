-- Prove2me | solution 1 for GlobalTheory.FramedCMPointCompare.lamPtSt_at_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:05:31.635949+00:00
-- url     : https://prove2.me/submissions/554cc678-acfd-436c-92e0-55bb475f473e

import Mathlib
import Definitions.hex_d0.hex_99.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LamPtClauses
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_ef.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_EvidentLattices_LatticeLetterSources
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RigidifiedSectionCorrespondenceExistsUniqueNonva
import Definitions.hex_d0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeEqSpanHostIdealSmul
import Definitions.hex_a2.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ClausesIffExistsUnique
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_FramedCMPointCompare_conclusion_iff
import Theorems.hex_4f.hex_e3.Thm_GlobalTheory_FramedCMPointCompare_lattice_iff
import Theorems.hex_97.hex_1b.Thm_GlobalTheory_FramedCMPointCompare_frame_eq
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
theorem _root_.solution (T : Core D) (j : ℕ) (La : ℝ) :
    LamPtSt T j La ↔ (LawsCore T → InR D j →
      ∀ (k : (T.U j T.σ₀).Comp) (Xx : DataX D.host.E D.R.r) (hX : Xx.toData = (T.U j T.σ₀).X k),
        Xx.Λ = Submodule.span (𝓞 D.host.E) {v | ∃ a ∈ D.host.AA, ∃ u ∈ Xx.L', v = a • u} →
        ∀ (x₀ : ((T.U j T.σ₀).X k).dom) (lam : Fin D.R.r → Fin D.R.r → D.host.E),
          LamBasis Xx La (IndefiniteRowSideFullHecke.LatticeLetterSources.frameOf Xx hX x₀.1) lam →
          letI := T.Q.H.starRing
          ∃ (o : IndefiniteRowSideFullHecke.LatticeLetterSources.CMObj (T.Q.Dw j) T.Q.c) (L : IndefiniteRowSideFullHecke.LatticeLetterSources.LamLetters o) (σ₁ : o.K₁ →+* ℂ)
            (y : FrPt (T.Q.Xo j) T.Q.c o.K₁) (eY : o.xB.P.A.left ⟶ (T.Q.Xo j).univ.t.G.left),
            IndefiniteRowSideFullHecke.LatticeLetterSources.LamPtClauses (T.U j T.σ₀) k x₀ La o L σ₁ y eY) :=
  ⟨fun h hT hj k Xx hX hL x₀ lam hb => (conclusion_iff T j La k x₀).1
      (h hT hj k x₀ Xx hX ((lattice_iff hT hj k Xx hX).2 hL) lam ((frame_eq Xx hX x₀.1).symm ▸ hb)),
    fun h hT hj k x₀ Xx hX hL lam hb => (conclusion_iff T j La k x₀).2
      (h hT hj k Xx hX ((lattice_iff hT hj k Xx hX).1 hL) x₀ lam (frame_eq Xx hX x₀.1 ▸ hb))⟩
end GlobalTheory.FramedCMPointCompare
