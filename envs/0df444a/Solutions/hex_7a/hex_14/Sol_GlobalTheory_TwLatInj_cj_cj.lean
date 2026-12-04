-- Prove2me | solution 1 for GlobalTheory.TwLatInj.cj_cj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:53:24.627722+00:00
-- url     : https://prove2.me/submissions/81ea2449-b058-44ea-8201-1c1a5114993f

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_e7.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ValIrreducible
import Definitions.hex_44.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulHomInjective
import Definitions.hex_e2.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjIffMulNormInvAlg
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.TwLatInj
open GlobalTheory.TwOrbLat GlobalTheory.TwLat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {w : Pl E} {K : GlobalTheory.UnitLemma.UQ}
  (e : K.E ≃+* w.adicCompletion E) {B : GlobalTheory.UnitLemma.InvAlg K} {m : ℕ} (b : Module.Basis (Fin m) K.E B.A)
namespace GlobalTheory.TwLatInj
theorem _root_.solution (he : ∀ x, e (K.c x) = cj w (e x)) (z : w.adicCompletion E) : cj w (cj w z) = z := by
  obtain ⟨k, rfl⟩ := e.surjective z
  rw [← he, ← he, K.c_c]
end GlobalTheory.TwLatInj
