-- Prove2me | solution 1 for P2M_GlobalTheory_AdIsom_exists_orth_basis__904eeedf4bc2
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:07:33.04493+00:00
-- url     : https://prove2.me/submissions/fc14ac96-4706-4a65-b90c-1d9ad8dcab77

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_94.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGLOfIsVecBasisAt
import Theorems.hex_a9.hex_fe.Thm_GlobalTheory_AdIsom_exists_orth
import Theorems.hex_a1.hex_9c.Thm_GlobalTheory_AdIsom_exists_orth_basis
import Theorems.hex_fe.hex_bf.Thm_GlobalTheory_StdFrames_idM_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Links
open Formalism.IndefR.Datum (IsSelfDualC)
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP cO)
open GlobalTheory.NormSum.AdLattice (lat)
variable {D : D7}
theorem solution {V : HSp D} {Λ : Lat V} (hΛ : IsSelfDualC V Λ) {S : Finset (Pl D.host.E)}
    (hS : IndefiniteRowSideFullHecke.FlatSpaceComponents.IsSplitSet S) {n : ℕ} (B : Pl D.host.E → Matrix (Fin V.rank) (Fin n) (EAf D))
    (h : ∀ w ∈ S, IsBasisAt V w Λ (B w)) :
    ∃ β : GL (Fin V.rank) (EAf D), Λ = lat β ∧ gramOf V β = 1 ∧
      ∀ w ∈ S, idem w • (HMul.hMul β.val (idM (EAf D) V.rank n)) = B w := by
  by_cases hn : n = V.rank
  · subst hn
    simpa only [idM_self, Matrix.mul_one] using exists_orth_basis hΛ hS B h
  · obtain ⟨β, h1, h2⟩ := exists_orth hΛ
    exact ⟨β, h1, h2, fun w hw => absurd (h w hw).1 hn⟩
