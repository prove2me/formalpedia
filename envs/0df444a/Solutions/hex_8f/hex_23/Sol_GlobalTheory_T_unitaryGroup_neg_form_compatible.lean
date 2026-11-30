-- Prove2me | solution 1 for GlobalTheory.T.unitaryGroup_neg_form_compatible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:49:51.400885+00:00
-- url     : https://prove2.me/submissions/92454f5e-f44d-470f-aa4e-f11b693dd86c

import Mathlib
import Definitions.hex_2b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryGroupNegFormCompatible
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryGroupNegFormCompatibleStatement
import Theorems.hex_5c.hex_ef.Thm_GlobalTheory_unitary_neg_same


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (M : ℕ) (J J' : Matrix (Fin M) (Fin M) E), J' = -J → ∃ φ : HA (AF F) σ J ≃ₜ* HA (AF F) σ J', (∀ h, HA.mat (AF F) σ J' (φ h) = HA.mat (AF F) σ J h) ∧ (∀ h, h ∈ HFinIn (AF F) σ J ↔ φ h ∈ HFinIn (AF F) σ J') ∧ ∀ (L : Set (Fin M → E)) h, h ∈ StabFin.SFin σ J L ↔ φ h ∈ StabFin.SFin σ J' L := by
  first | exact @GlobalTheory.unitary_neg_same | exact GlobalTheory.unitary_neg_same | (intros; apply GlobalTheory.unitary_neg_same <;> assumption)
end _root_.GlobalTheory.T
