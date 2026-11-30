-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.g_locPrincipal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:11:55.772968+00:00
-- url     : https://prove2.me/submissions/c39c4a5f-c1f9-421d-b749-7c2a6c258513

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
omit [StarRing E]
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {P₀ : Ideal (𝓞 E)} (hP : P₀.IsMaximal) :
    ∃ a ∈ P₀, a ≠ 0 ∧ ∃ j, j ∉ P₀ ∧ ∀ p ∈ P₀, ∃ o, j * p = a * o := by
  have hne : P₀ ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField E)
  obtain ⟨a, ha1, ha2⟩ := Ideal.exists_mem_pow_notMem_pow_succ P₀ hne hP.ne_top 1
  rw [pow_one] at ha1
  obtain ⟨J, hJ⟩ := Ideal.dvd_span_singleton.2 ha1
  have hJP : ¬ J ≤ P₀ := by
    intro hle
    apply ha2
    have : Ideal.span {a} ≤ P₀ ^ (1 + 1) := by
      rw [hJ, pow_succ, pow_one]; exact Ideal.mul_mono_right hle
    exact this (Ideal.mem_span_singleton_self a)
  obtain ⟨j, hjJ, hjP⟩ := SetLike.not_le_iff_exists.1 hJP
  refine ⟨a, ha1, ?_, j, hjP, ?_⟩
  · rintro rfl
    exact ha2 (zero_mem _)
  · intro p hp
    have : p * j ∈ Ideal.span {a} := by rw [hJ]; exact Ideal.mul_mem_mul hp hjJ
    obtain ⟨o, ho⟩ := Ideal.mem_span_singleton'.1 this
    exact ⟨o, by rw [mul_comm j p, ← ho, mul_comm]⟩
end Formalism.MainNotions.LatticeGluingRadicals
