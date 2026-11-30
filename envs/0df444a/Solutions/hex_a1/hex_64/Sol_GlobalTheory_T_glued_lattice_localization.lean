-- Prove2me | solution 1 for GlobalTheory.T.glued_lattice_localization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:28:39.111227+00:00
-- url     : https://prove2.me/submissions/bf0e6cf1-f113-46ca-a5fd-0ad340908d85

import Mathlib
import Definitions.hex_28.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GluedLatticeLocalization
import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
import Definitions.hex_67.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GluedLatticeLocalizationStatement
import Theorems.hex_15.hex_85.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_locAt_glued


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] (n : ℕ) (T : FinitePlace L → Matrix (Fin n) (Fin n) L), (∀ v, (T v).det ≠ 0) → {v : FinitePlace L | ¬ UnitAt v (T v)}.Finite → ∀ v, locAt v (glued T) = locAt v (frame (T v)) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.locAt_glued | exact GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.locAt_glued | (intros; apply GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.locAt_glued <;> assumption)
end _root_.GlobalTheory.T
