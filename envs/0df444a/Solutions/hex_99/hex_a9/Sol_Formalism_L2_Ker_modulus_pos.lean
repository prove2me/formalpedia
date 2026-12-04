-- Prove2me | solution 1 for Formalism.L2.Ker.modulus_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:07:50.762352+00:00
-- url     : https://prove2.me/submissions/a2124910-a067-40ca-ab45-cdcd80bf6079

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_ba.hex_f7.Thm_Formalism_L2_Ker_qOf_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
namespace Formalism.L2.Ker
theorem _root_.solution (u : Pr.Word) (hT : 0 < Pr.T u) : 0 < cAof sel mu cst * cBof sel mu cst u := by
  have h : 0 < ∏ P : rowSG Pr sel mu, Col.qOf P.1 := Finset.prod_pos fun P _ => qOf_pos P.1
  unfold cAof cBof
  exact Nat.mul_pos (pow_pos h _) (Nat.mul_pos hT (pow_pos h _))
end Formalism.L2.Ker
