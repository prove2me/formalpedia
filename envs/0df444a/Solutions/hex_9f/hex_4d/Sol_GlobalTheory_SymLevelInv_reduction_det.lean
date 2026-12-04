-- Prove2me | solution 1 for GlobalTheory.SymLevelInv.reduction_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:18:18.330435+00:00
-- url     : https://prove2.me/submissions/96522a80-dd40-4122-b485-358cf0140d06

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.SymLevelInv
open Loc LocE
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))
namespace GlobalTheory.SymLevelInv
theorem _root_.solution {t : ℕ} (A : Matrix (Fin t) (Fin t) E) (h : ∀ i j, IntAt P (A i j)) :
    redP P A.det = (Matrix.of fun i j => redP P (A i j)).det := by
  let B : Matrix (Fin t) (Fin t) (intRing P) := Matrix.of fun i j => ⟨A i j, h i j⟩
  have h1 : A.det = (intRing P).subtype B.det := by
    rw [RingHom.map_det]; rfl
  have h2 : (Matrix.of fun i j => redP P (A i j)).det = redHom P B.det := by
    rw [RingHom.map_det]; rfl
  rw [h1, h2]; rfl
end GlobalTheory.SymLevelInv
