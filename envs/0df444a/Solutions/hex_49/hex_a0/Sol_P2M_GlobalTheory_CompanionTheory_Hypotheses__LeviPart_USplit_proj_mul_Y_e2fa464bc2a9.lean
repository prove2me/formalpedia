-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_proj_mul_Y_e2fa464bc2a9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:31:45.873914+00:00
-- url     : https://prove2.me/submissions/dc34e22e-cd6a-4637-8e16-f492a5aad6ed

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_f0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
import Definitions.hex_38.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HermitianPartLeLevi
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_2c.hex_f4.Thm_GlobalTheory_CompanionTheory_LeviGen_prX_mul_Y
import Theorems.hex_02.hex_64.Thm_GlobalTheory_CompanionTheory_LeviGen_prY_mul_Y


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.USplit
open GlobalTheory.CompanionTheory.LeviGen (prj prX prY onPart ind)
open Formalism.UG (cT)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.USplit
theorem _root_.solution (hW : IsWittFrame σ J X Y) (I : Set (Fin r)) :
    P σ J X Y I * Y = Y * diagonal (ind I : Fin r → E) := by
  rw [P, prj, Matrix.add_mul, GlobalTheory.CompanionTheory.LeviGen.prX_mul_Y hW.yy, GlobalTheory.CompanionTheory.LeviGen.prY_mul_Y hW.xy, zero_add]
end GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.USplit
