-- Prove2me | solution 1 for GlobalTheory.T.torsionPointOperator_symmetricFrame_fieldExtension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:00:53.368375+00:00
-- url     : https://prove2.me/submissions/94e3c65c-beda-4834-9d22-37e2e79eda39

import Mathlib
import Definitions.hex_6e.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointOperatorSymmetricFrameFieldExtension
import Definitions.hex_67.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamExt
import Definitions.hex_fe.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointOperatorSymmetricFrameFieldExtensionStatement
import Theorems.hex_2c.hex_18.Thm_GlobalTheory_Mum_Desc_phiRel_famExt
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.Mum.Desc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [CharZero R] (I : Ideal R), AdmBase R I → ∀ (D : DegData R I) (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] (em : Kb R →ₐ[FractionRing R] F) (N : ℕ), Odd N → ∀ (p : QkPt D.toPre (Kb R) N) (w : GlobalTheory.UT.Frm D.toPre (Kb R) N p.g.b) (p' : QkPt D.toPre F N) (w' : GlobalTheory.UT.Frm D.toPre F N p'.g.b), GlobalTheory.UT.TXFrame N p w → GlobalTheory.UT.TXFrame N p' w' → QkExt em.toRingHom p p' → ∀ s s₁, PhiRel D.toPre (Kb R) N p w s s₁ → PhiRel D.toPre F N p' w' (famExt D.toPre em N s) (famExt D.toPre em N s₁) := by
  first | exact @GlobalTheory.Mum.Desc.phiRel_famExt | exact GlobalTheory.Mum.Desc.phiRel_famExt | (intros; apply GlobalTheory.Mum.Desc.phiRel_famExt <;> assumption)
end _root_.GlobalTheory.T
