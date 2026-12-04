-- Prove2me | solution 1 for GlobalTheory.AdIsom.exists_GL_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:02:11.536+00:00
-- url     : https://prove2.me/submissions/b983a836-7870-481d-bd6f-429ad1a8679c

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_94.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGLOfIsVecBasisAt
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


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
open Formalism.UG
variable {A : Type} [CommRing A]
namespace GlobalTheory.AdIsom
theorem _root_.solution {n : ℕ} {e : A} (he : e * e = e) {B C : Matrix (Fin n) (Fin n) A} (hB : e • B = B)
    (h : B * C = e • (1 : Matrix (Fin n) (Fin n) A)) : ∃ M : GL (Fin n) A, e • M.val = B := by
  have h1 : (e • B + (1 - e) • (1 : Matrix (Fin n) (Fin n) A)) * (e • C + (1 - e) • 1) = 1 := by
    rw [GlobalTheory.IdemSupport.mix_mul he, h, smul_smul, he, one_mul, GlobalTheory.IdemSupport.mix_self]
  refine ⟨⟨_, _, h1, mul_eq_one_comm.1 h1⟩, ?_⟩
  change e • (e • B + (1 - e) • (1 : Matrix (Fin n) (Fin n) A)) = B
  rw [smul_add, smul_smul, smul_smul, mul_sub, he, mul_one, sub_self, zero_smul, add_zero, hB]
end GlobalTheory.AdIsom
