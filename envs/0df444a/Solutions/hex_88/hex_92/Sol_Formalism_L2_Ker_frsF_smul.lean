-- Prove2me | solution 1 for Formalism.L2.Ker.frsF_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:50:02.307731+00:00
-- url     : https://prove2.me/submissions/f0d3cc69-3141-4a5b-807c-96d5b054aac2

import Mathlib
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_d0.hex_de.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivFr
import Theorems.hex_26.hex_e3.Thm_Formalism_L2_Ker_liftFr_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {R : Ranks}
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
namespace Formalism.L2.Ker
theorem _root_.solution {u : Pr.Word} {j : ℕ} (p : ChPt (R := R) sel mu u j)
    (Λ : LevFam X.E X.K (R.N j) Pr.vGs) (Θ : LevQFam X.E X.K (R.N j) (QE sel (mu : Chr X.F X.E X.K)))
    (g : FrmG Λ Θ) (P : rowSG Pr sel mu) (hP : P.1 ∈ Pr.vGs) :
    ∃ κ : ↥(GLint X.E (R.N j) P.1), frsF sel mu (g • p) P = g.1.1 * frsF sel mu p P * κ.1 ∧
      ∀ x ∈ stdAt X.E (R.N j) P.1, redV P.1 (κ.1 x) =
        (((g.2.1 : GLG X.E (R.N j) Pr.vGs) ⟨P.1, hP⟩)⁻¹ : GL _ _).1.mulVec (redV P.1 x) := by
  have e : (g • p).deco = ((g.1, (g.2.1 : GLG X.E (R.N j) Pr.vGs)) : UF X.E (R.N j) × GLG X.E (R.N j) Pr.vGs) • p.deco := rfl
  unfold frsF
  rw [dif_pos hP, dif_pos hP, e]
  exact liftFr_smul p.deco (g.1, (g.2.1 : GLG X.E (R.N j) Pr.vGs)) ⟨P.1, hP⟩
end Formalism.L2.Ker
