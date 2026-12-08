-- Prove2me | solution 1 for Formalism.L2.Col.pc_mem_locLat_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:29:33.196047+00:00
-- url     : https://prove2.me/submissions/ed5bb477-dce9-4fff-85e3-757e342b9cb3

import Definitions.hex_6c.hex_81.Def_Formalism_LocalToGlobal_Columns_RefXi1Above
import Definitions.hex_56.hex_43.Def_Formalism_LocalToGlobal_Columns_ExistsYOfOfMemYbSet
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
variable {sel mu cst}
open Classical
namespace Formalism.L2.Col
theorem _root_.solution (hQ : ∀ P : rowSG Pr sel mu, P.1 ∈ Pr.vGs) {n : ℕ} (N : Submodule (𝓞 X.E) (Sp X.E n)) (v : Sp X.E n) :
    v ∈ locLat (rowSG Pr sel mu) N (fun P => if P.1 ∈ Pr.vGs then 0 else (cst.M : ℤ)) ↔ ∀ w : Pr.vGs, v ∈ localization₂ w.1.asIdeal N := by
  classical
  rw [mem_locLat]
  constructor
  · intro h w
    have h1 := h ⟨w.1, Finset.mem_union_left _ w.2⟩
    rw [if_pos w.2, zpow_zero, inv_one, one_smul] at h1
    exact h1
  · intro h P
    rw [if_pos (hQ P), zpow_zero, inv_one, one_smul]
    exact h ⟨P.1, hQ P⟩
end Formalism.L2.Col
