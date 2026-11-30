-- Prove2me | solution 1 for GlobalTheory.Doubling.aH_ioDiag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:59:24.674154+00:00
-- url     : https://prove2.me/submissions/e02ac8c6-d0ab-4b03-9a91-c5eeb509a553

import Mathlib
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_Doubling_val_detH
import Theorems.hex_46.hex_8e.Thm_GlobalTheory_Doubling_coe_ioDiag
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Doubling.val_aOf



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {m n : ℕ}
variable {J : Matrix (Fin n) (Fin n) E} (Q : Matrix (Fin (n + n)) (Fin (n + n)) E)
variable {R σ Q} (h : Q = dblGram finSumFinEquiv J)
namespace GlobalTheory.Doubling
theorem _root_.solution (g : HA R σ J) : aH R σ Q (ioDiag h g) = detH R σ J g := by
  ext
  rw [val_aOf, coe_ioDiag, matHom_ioH, val_blkGL, leviMat_blkMat, val_detH]
end GlobalTheory.Doubling
