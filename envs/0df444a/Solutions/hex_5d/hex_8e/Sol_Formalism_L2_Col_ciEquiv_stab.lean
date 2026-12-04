-- Prove2me | solution 1 for Formalism.L2.Col.ciEquiv_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:37:43.967323+00:00
-- url     : https://prove2.me/submissions/addc3630-be3b-4eb7-b25d-7ab2bada6414

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_43.hex_1f.Thm_Formalism_L2_Col_ciEquiv_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {N : ℕ} {M M' : Matrix (Fin N) (Fin N) E} {h1 : M * M' = 1} {h2 : M' * M = 1} {L : Submodule (𝓞 E) (Sp E N)}
    (hM : ∀ v ∈ L, M.mulVec v ∈ L) (hM' : ∀ v ∈ L, M'.mulVec v ∈ L) : ciEquiv M M' h1 h2 ∈ stabL E N L := by
  show ∀ x, ciEquiv M M' h1 h2 x ∈ L ↔ x ∈ L
  intro x
  rw [ciEquiv_apply]
  constructor
  · intro h
    have h' := hM' _ h
    rwa [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec] at h'
  · exact hM x
end Formalism.L2.Col
