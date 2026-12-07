-- Prove2me | solution 1 for GlobalTheory.MovedSplitEq.isFrame_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:19:18.302931+00:00
-- url     : https://prove2.me/submissions/311ffba0-7dee-404c-8a30-0f12749dcd2b

import Mathlib
import Definitions.hex_f2.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitOff
import Definitions.hex_03.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VertexLatticeEqAtMulSplitSupported
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open scoped TensorProduct
open GlobalTheory.MovedDict Formalism.L2.Ker GlobalTheory.SignedHC
open scoped TensorProduct
open GlobalTheory.MovedDict Formalism.L2.Ker GlobalTheory.SignedHC
noncomputable section
open GlobalTheory GlobalTheory.MovedSplitEq
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.MovedSplitEq
theorem _root_.solution {n : ℕ} (Λ C : Submodule (𝓞 E) (Fin n → E)) (u β : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (hβ : IsFrame β C)
    (hu : ∀ w, w ∈ Formalism.L2.Herm.hatL (F := F) C ↔ u.1 *ᵥ w ∈ Formalism.L2.Herm.hatL (F := F) Λ) : IsFrame (u * β) Λ := by
  intro x
  have h1 := hu ((u⁻¹).1 *ᵥ x)
  rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at h1
  rw [← h1, hβ _, Matrix.mulVec_mulVec, _root_.mul_inv_rev, Units.val_mul]
end GlobalTheory.MovedSplitEq
