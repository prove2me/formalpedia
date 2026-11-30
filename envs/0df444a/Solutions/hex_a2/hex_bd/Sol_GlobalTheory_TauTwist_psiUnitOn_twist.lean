-- Prove2me | solution 1 for GlobalTheory.TauTwist.psiUnitOn_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:36:07.274135+00:00
-- url     : https://prove2.me/submissions/dbffd099-35c7-46d6-ad12-12d640f56bf9

import Mathlib
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Definitions.hex_38.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsHomDivMulRefine
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
import Theorems.hex_13.hex_a0.Thm_GlobalTheory_TauTwist_psiUnitOn_rescale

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
include hw
omit hw ht
namespace GlobalTheory.TauTwist
theorem _root_.solution (w : O) (t₀ : D.X → D.X → Rˣ) {χ : D.X} {U : Set (Sp R)} (h : PsiUnitOn D χ U) :
    PsiUnitOn (twist D w fun y x => Units.map (algebraMap R (FractionRing R)).toMonoidHom (t₀ y x)) χ U :=
  psiUnitOn_rescale _ (t₀ χ (w • χ)) rfl h
end GlobalTheory.TauTwist
