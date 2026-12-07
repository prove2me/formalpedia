-- Prove2me | solution 1 for GlobalTheory.ThK.LemF.QuotInv.StabCoord.at_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:46:06.708468+00:00
-- url     : https://prove2.me/submissions/e40f4643-a9e5-44d8-90fa-ff38c642b042

import Mathlib
import Definitions.hex_5e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabAtPair
import Definitions.hex_fe.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousMatPair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.QuotInv GlobalTheory.ThK.LemF.QuotInv.StabCoord
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF.QuotInv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
variable {R : Type} [Zero R] {ev : AF F → R}
namespace GlobalTheory.ThK.LemF.QuotInv.StabCoord
theorem _root_.solution {m k : ℕ} (A : Matrix (Fin k) (Fin m) (AE F E)) {w : Fin m → AE F E} (hw : At ev w) :
    At ev (A *ᵥ w) := fun u hu => by
  rw [← Matrix.mulVec_smul, hw u hu, Matrix.mulVec_zero]
end GlobalTheory.ThK.LemF.QuotInv.StabCoord
