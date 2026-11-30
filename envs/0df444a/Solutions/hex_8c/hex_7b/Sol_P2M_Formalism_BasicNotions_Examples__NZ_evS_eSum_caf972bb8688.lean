-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_evS_eSum_caf972bb8688
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:00:04.650025+00:00
-- url     : https://prove2.me/submissions/5b0f3b09-071f-42a2-85e9-9e22073d4a7a

import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeE
import Definitions.hex_0d.hex_3c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeC
import Definitions.hex_d6.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeF
import Theorems.hex_88.hex_b9.Thm_P2M_Formalism_BasicNotions_Examples__NZ_evS_zero_1e060cc4a4ba
import Theorems.hex_17.hex_9f.Thm_P2M_Formalism_BasicNotions_Examples__NZ_evS_sum_d8cdf6e066f5
import Theorems.hex_9d.hex_5c.Thm_P2M_Formalism_BasicNotions_Examples__NZ_evS_tens_8da75d64bf84

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open MonoidAlgebra
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K]
variable {I : Type} [Fintype I] {G : I → Type} [∀ i, Group (G i)] [∀ i, Finite (G i)]
variable {L : I → Type} [∀ i, Fintype (L i)] (E : ∀ i, L i → MonoidAlgebra K (G i)) (S : (∀ i, L i) → Prop)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (ψ : ∀ i, G i → K) (b : ∀ i, L i) (hb : S b)
    (hδ : ∀ i l, evS (ψ i) (E i l) = if l = b i then 1 else 0) :
    evS (fun g : ∀ i, G i => ∏ i, ψ i (g i)) (eSum E S) = 1 := by
  unfold eSum
  rw [evS_sum, Finset.sum_eq_single b]
  · rw [if_pos hb, evS_tens]
    exact Finset.prod_eq_one fun i _ => by rw [hδ, if_pos rfl]
  · intro a _ hab
    split_ifs
    · rw [evS_tens]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hδ, if_neg hi])
    · exact evS_zero _
  · intro h; exact absurd (Finset.mem_univ _) h
end Formalism.BasicNotions.Examples₂.NZ
