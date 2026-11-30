-- Prove2me | solution 1 for GlobalTheory.TauTwist.psiEven_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:27:44.252931+00:00
-- url     : https://prove2.me/submissions/caa64734-89e2-4f82-814a-0dc822be71d4

import Mathlib
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Definitions.hex_38.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsHomDivMulRefine
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
import Theorems.hex_26.hex_c7.Thm_GlobalTheory_TauTwist_IsScalarForm_refine_neg
import Theorems.hex_8e.hex_da.Thm_GlobalTheory_TauTwist_val_psi_twist
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TauTwist
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusExt
variable {R : Type} [CommRing R] [IsDomain R]
variable {O : Type} [CommRing O] [StarRing O]
variable {D : DegPre R}
variable [Module O D.X] {w : O} {t : D.X → D.X → (FractionRing R)ˣ}
variable (hw : w + star w = 1) (ht : IsScalarForm O t)
include ht
namespace GlobalTheory.TauTwist
theorem _root_.solution (w : O) (h : D.PsiEven) : (twist D w t).PsiEven := fun χ =>
  corr_of_val D.P.isLB fun y J hJ => by
    have e := (val_mul hJ _ _ _).symm.trans (val_corr hJ (h χ) (𝟙 _))
    refine (val_mul hJ _ _ _).trans ((congrArg₂ (· * ·) (val_psi_twist w t (-χ) _ hJ) rfl).trans
      (Eq.trans ?_ (val_psi_twist w t χ _ hJ).symm))
    rw [ht.refine_neg, ← e, _root_.mul_assoc]
end GlobalTheory.TauTwist
