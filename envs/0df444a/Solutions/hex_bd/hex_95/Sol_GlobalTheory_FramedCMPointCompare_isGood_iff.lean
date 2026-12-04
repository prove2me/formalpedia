-- Prove2me | solution 1 for GlobalTheory.FramedCMPointCompare.isGood_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:41:36.300516+00:00
-- url     : https://prove2.me/submissions/07cbff8b-8bc3-4818-b003-a205bb52b366

import Mathlib
import Definitions.hex_d0.hex_99.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LamPtClauses
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_ef.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_EvidentLattices_LatticeLetterSources
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RigidifiedSectionCorrespondenceExistsUniqueNonva
import Definitions.hex_d0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeEqSpanHostIdealSmul
import Definitions.hex_a2.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ClausesIffExistsUnique
import Theorems.hex_98.hex_fd.Thm_GlobalTheory_FramedCMPointCompare_isLetter_iff
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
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
variable [StarRing (𝓞 E)] {nΨ n' : ℕ}
variable {o : LamObj c nΨ n'}
namespace GlobalTheory.FramedCMPointCompare
theorem _root_.solution (L : LamLetters o) : L.IsGood ↔ (lettersEquiv o L).IsGood := by
  have h₁ : Function.Bijective L.src ↔ Function.Bijective (lettersEquiv o L).src :=
    (Equiv.comp_bijective L.src (srcEquiv o)).symm
  have h₄ : (∀ k, ∃ w, L.IsLetter k w ∧ IsLieComb (L.U k) o.xB.v w) ↔
      ∀ k, ∃ w, (lettersEquiv o L).IsLetter k w ∧ IsLieComb (L.U k) o.xB.v w :=
    forall_congr' fun k => exists_congr fun w => and_congr_left' (isLetter_iff L k w)
  refine (and_congr h₁ (and_congr (forall_congr' fun b => forall_congr' fun i => ?_)
    ((and_congr h₄ (forall_congr' fun k => ?_)).trans and_comm))).trans
    ((and_congr_right fun _ => and_assoc.symm).trans and_assoc.symm)
  · show _ ↔ (srcEquiv o (L.src (L.e ⟨b, i⟩))).chr = b ∧ (srcEquiv o (L.src (L.e ⟨b, i⟩))).copy = (i : ℕ)
    rcases L.src (L.e ⟨b, i⟩) with ⟨_, _⟩ | ⟨_, _⟩ <;> exact Iff.rfl
  · show _ ↔ L.ℓ k = (srcEquiv o (L.src k)).line
    rcases L.src k with ⟨_, _⟩ | ⟨_, _⟩ <;> exact Iff.rfl
end GlobalTheory.FramedCMPointCompare
