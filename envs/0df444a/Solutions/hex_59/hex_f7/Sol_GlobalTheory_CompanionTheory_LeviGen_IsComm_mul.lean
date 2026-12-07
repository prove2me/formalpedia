-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeviGen.IsComm.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:56:04.64562+00:00
-- url     : https://prove2.me/submissions/7ee6c929-0750-4c56-8491-4ca4b53a8f25

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
import Theorems.hex_40.hex_80.Thm_GlobalTheory_CompanionTheory_LeviGen_prX_mul_prX
import Theorems.hex_c1.hex_ba.Thm_GlobalTheory_CompanionTheory_LeviGen_prY_mul_prY
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open Formalism.UG (cT)
noncomputable section
open Matrix
open Formalism.UG (cT)
noncomputable section
open Matrix
open Formalism.UG (cT)
noncomputable section
open Matrix
open Formalism.UG (cT)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviGen
variable {A : Type} [CommRing A] {s : A →+* A} {n r : ℕ} {J : Matrix (Fin n) (Fin n) A}
  {X Y : Matrix (Fin n) (Fin r) A}
variable {G : Matrix (Fin n) (Fin n) A}
namespace GlobalTheory.CompanionTheory.LeviGen
namespace IsComm
theorem _root_.solution (hxy : cT s X * J * Y = 1) (hyx : cT s Y * J * X = 1) {d e : Fin r → A} (hd : IsComm s J X Y G d)
    (he : IsComm s J X Y G e) : IsComm s J X Y G (d * e) := by
  refine ⟨?_, ?_⟩
  · rw [← prX_mul_prX hyx, ← Matrix.mul_assoc, hd.1, Matrix.mul_assoc, he.1, Matrix.mul_assoc]
  · rw [← prY_mul_prY hxy, ← Matrix.mul_assoc, hd.2, Matrix.mul_assoc, he.2, Matrix.mul_assoc]
end IsComm
end GlobalTheory.CompanionTheory.LeviGen
