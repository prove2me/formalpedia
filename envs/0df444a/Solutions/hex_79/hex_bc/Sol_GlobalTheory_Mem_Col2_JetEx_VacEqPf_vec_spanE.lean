-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.JetEx.VacEqPf.vec_spanE
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:54:24.940343+00:00
-- url     : https://prove2.me/submissions/a1201ffe-bb52-4ab0-ab50-91a591f3fb7a

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_a4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAlgOfFinite
import Definitions.hex_96.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmulLatMatOf
import Theorems.hex_32.hex_eb.Thm_GlobalTheory_Mem_Col2_JetEx_VacEqPf_vec_add
import Theorems.hex_45.hex_62.Thm_GlobalTheory_Mem_Col2_JetEx_VacEqPf_vec_smulE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.JetEx GlobalTheory.Mem.Col2.JetEx.VacEqPf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2.JetEx
variable {D : D7} {X : Fields} (s : Seam D X)
theorem solution {n : ℕ} (T : Set (Sp X.E n)) {x : Sp X.E n} (hx : x ∈ Submodule.span X.E T) :
    vec s x ∈ Submodule.span D.host.E (vec s '' T) := by
  induction hx using Submodule.span_induction with
  | mem x h => exact Submodule.subset_span ⟨x, h, rfl⟩
  | zero =>
    have : vec s (0 : Sp X.E n) = 0 := by funext i; simp [vec]
    rw [this]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [vec_add s]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [vec_smulE s]; exact Submodule.smul_mem _ _ hx
