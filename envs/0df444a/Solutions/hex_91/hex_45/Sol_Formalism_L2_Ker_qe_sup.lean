-- Prove2me | solution 1 for Formalism.L2.Ker.qe_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:15:54.994266+00:00
-- url     : https://prove2.me/submissions/11c14e8f-90c1-470b-92d3-49e8594cdfbb

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC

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
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.Ker
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (q : 𝓞 E) (hq : q ∈ P.asIdeal) (hq2 : q ∉ P.asIdeal ^ 2) :
    Ideal.span {q} ⊔ P.asIdeal ^ 2 = P.asIdeal := by
  have hlt : P.asIdeal ^ (1 + 1) < Ideal.span {q} ⊔ P.asIdeal ^ 2 := by
    refine lt_of_le_of_ne le_sup_right fun h => hq2 ?_
    show q ∈ P.asIdeal ^ (1 + 1)
    rw [h]
    exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self q)
  have hle : Ideal.span {q} ⊔ P.asIdeal ^ 2 ≤ P.asIdeal ^ 1 := by
    rw [pow_one]
    exact sup_le ((Ideal.span_singleton_le_iff_mem _).2 hq) (Ideal.pow_le_self two_ne_zero)
  have h := Ideal.eq_prime_pow_of_succ_lt_of_le P.ne_bot hlt hle
  rwa [pow_one] at h
end Formalism.L2.Ker
