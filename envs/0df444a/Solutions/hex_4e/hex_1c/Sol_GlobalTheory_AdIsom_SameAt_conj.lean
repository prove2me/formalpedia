-- Prove2me | solution 1 for GlobalTheory.AdIsom.SameAt.conj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:53:38.358803+00:00
-- url     : https://prove2.me/submissions/52eb19fd-f8d9-4e47-ba80-4b84a0fe9421

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_94.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGLOfIsVecBasisAt
import Theorems.hex_1c.hex_ae.Thm_GlobalTheory_AdIsom_cjA_idem
import Theorems.hex_e8.hex_6e.Thm_GlobalTheory_AdIsom_hA_smul_left
import Theorems.hex_11.hex_62.Thm_GlobalTheory_AdIsom_hA_smul_right
import Theorems.hex_cf.hex_7d.Thm_GlobalTheory_AdIsom_idem_mem
import Theorems.hex_93.hex_15.Thm_GlobalTheory_AdIsom_idem_mul_self
import Theorems.hex_5b.hex_d8.Thm_GlobalTheory_AdIsom_mem_hat_iff_of_selfDual
import Theorems.hex_40.hex_e9.Thm_GlobalTheory_AdIsom_smul_mem_hat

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
theorem solution {V : HSp D} {Q : Pl D.host.E} {Λ Λ' : Lat V} (h : IsSelfDualC V Λ) (h' : IsSelfDualC V Λ')
    (H : SameAt (cP Q) Λ Λ') : SameAt Q Λ Λ' := by
  have key : ∀ {Λ Λ' : Lat V}, IsSelfDualC V Λ → IsSelfDualC V Λ' → SameAt (cP Q) Λ Λ' → ∀ y,
      idem Q • y ∈ hat Λ → idem Q • y ∈ hat Λ' := by
    intro Λ Λ' h h' H y hy
    rw [mem_hat_iff_of_selfDual h']
    intro x hx
    have := (mem_hat_iff_of_selfDual h _).1 hy _ ((H x).2 (smul_mem_hat (idem_mem _) hx))
    rw [hA_smul_left, hA_smul_right, cjA_idem, ← mul_assoc, idem_mul_self] at this
    rwa [hA_smul_right, cjA_idem]
  exact fun y => ⟨key h h' H y, key h' h (fun z => (H z).symm) y⟩
