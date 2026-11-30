-- Prove2me | solution 1 for GlobalTheory.NbVec.exists_u
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:01:04.14952+00:00
-- url     : https://prove2.me/submissions/ece61f9c-3ea5-44b5-a96b-7baa22ae92b6

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceOneIntegerConjDiffPrimeTo
import Definitions.hex_1e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTransvectionVectorsNeighbour
import Theorems.hex_9b.hex_bf.Thm_GlobalTheory_NbVec_int_of_mul
import Theorems.hex_36.hex_30.Thm_GlobalTheory_NbVec_exists_sub_mul
import Theorems.hex_62.hex_12.Thm_GlobalTheory_NbVec_IntE_add
import Theorems.hex_4b.hex_76.Thm_GlobalTheory_NbVec_IntE_sub
import Theorems.hex_94.hex_d2.Thm_GlobalTheory_NbVec_IntE_mul
import Theorems.hex_b2.hex_47.Thm_GlobalTheory_NbVec_intE_coe
import Theorems.hex_2d.hex_65.Thm_GlobalTheory_NbVec_intE_mul_conj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_08.hex_38.Thm_GlobalTheory_InertSign_conj_conj
import Theorems.hex_26.hex_3f.Thm_GlobalTheory_InertSign_sgO_coe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
open GlobalTheory GlobalTheory.NbVec
namespace GlobalTheory.NbVec
theorem _root_.solution {D : D7} {P : Ideal (𝓞 D.host.E)} (hP : P.IsMaximal) (hP0 : P ≠ ⊥) (hσ : ∀ a ∈ P, sgO D a ∈ P)
    {w : 𝓞 D.host.E} (hw : w - sgO D w ∉ P) {θ : D.host.E}
    (h : ∀ p ∈ P, IntE D ((p : D.host.E) * θ)) (hθ : ¬ IntE D θ) :
    ∃ u : 𝓞 D.host.E, ¬ IntE D ((u : D.host.E) * θ) ∧
      IntE D ((u : D.host.E) * θ + D.host.conj ((u : D.host.E) * θ)) := by
  have key : ∀ v : 𝓞 D.host.E, ¬ IntE D ((v : D.host.E) * θ - D.host.conj ((v : D.host.E) * θ)) →
      ∃ u : 𝓞 D.host.E, ¬ IntE D ((u : D.host.E) * θ) ∧
        IntE D ((u : D.host.E) * θ + D.host.conj ((u : D.host.E) * θ)) := by
    intro v hv
    have hv1 : ∀ p ∈ P, IntE D ((p : D.host.E) * ((v : D.host.E) * θ)) := fun p hp => by
      rw [mul_left_comm]; exact IntE.mul (intE_coe D v) (h p hp)
    have hη : ∀ p ∈ P, IntE D ((p : D.host.E) * ((v : D.host.E) * θ - D.host.conj ((v : D.host.E) * θ))) :=
      fun p hp => by rw [mul_sub]; exact IntE.sub (hv1 p hp) (intE_mul_conj hσ hv1 p hp)
    obtain ⟨u, hu⟩ := exists_sub_mul hP hP0 h hθ hη
    have hu' : IntE D ((v : D.host.E) * θ - D.host.conj ((v : D.host.E) * θ) - (u : D.host.E) * θ) := hu
    refine ⟨u, fun hi => hv ?_, ?_⟩
    · have := IntE.add hu' hi
      rwa [sub_add_cancel] at this
    · have h2 := hu'.conj
      rw [map_sub, map_sub, conj_conj] at h2
      have h3 := IntE.sub (IntE.sub (intE_coe D 0) hu') h2
      have h0 : ((0 : 𝓞 D.host.E) : D.host.E) = 0 := rfl
      convert h3 using 1
      rw [h0]; ring
  by_cases h1 : IntE D (((1 : 𝓞 D.host.E) : D.host.E) * θ - D.host.conj (((1 : 𝓞 D.host.E) : D.host.E) * θ))
  · refine key w fun h2 => hθ ?_
    have h1' : ((1 : 𝓞 D.host.E) : D.host.E) = 1 := rfl
    rw [h1', one_mul] at h1
    refine int_of_mul hP h hw ?_
    have h3 := IntE.sub h2 (IntE.mul (intE_coe D (sgO D w)) h1)
    have e : ((w - sgO D w : 𝓞 D.host.E) : D.host.E) = (w : D.host.E) - D.host.conj w := rfl
    rw [e]
    rw [map_mul, sgO_coe] at h3
    show IntE D _
    convert h3 using 1
    ring
  · exact key 1 h1
end GlobalTheory.NbVec
