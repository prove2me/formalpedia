-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_evS_eSum__e7dfe91ae01d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:58:55.327623+00:00
-- url     : https://prove2.me/submissions/29877996-82cf-453a-af2b-fe67f6163716

import Definitions.hex_06.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeH
import Definitions.hex_9a.hex_91.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeL
import Theorems.hex_17.hex_9f.Thm_P2M_Formalism_BasicNotions_Examples__NZ_evS_sum_d8cdf6e066f5
import Theorems.hex_9d.hex_5c.Thm_P2M_Formalism_BasicNotions_Examples__NZ_evS_tens_8da75d64bf84
import Theorems.hex_88.hex_b9.Thm_P2M_Formalism_BasicNotions_Examples__NZ_evS_zero_1e060cc4a4ba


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
open Formalism.BasicNotions NumberField IsDedekindDomain Polynomial
attribute [local instance] neZero_g fact_g Classical.propDecidable
variable {R : Ranks} (H : Host R)
variable (K : Type) [Field K] [CharZero K]
variable (Lb : Lbl H) (what₂ : Rows.Data R) (h : NHyp H what₂)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution {K : Type} [Field K] {I : Type} [Fintype I] [dI : DecidableEq I] {G : I → Type} [∀ i, Group (G i)]
    [∀ i, Finite (G i)] {L : I → Type} [∀ i, Fintype (L i)] (E : ∀ i, L i → MonoidAlgebra K (G i))
    (S : (∀ i, L i) → Prop) (ψ : ∀ i, G i → K) (b : ∀ i, L i) (hb : S b)
    (h1 : ∀ i, evS (ψ i) (E i (b i)) = 1) (h0 : ∀ i l, l ≠ b i → evS (ψ i) (E i l) = 0) :
    evS (fun g : ∀ i, G i => ∏ i, ψ i (g i)) (@eSum K _ I _ G _ _ L _ dI E S) = 1 := by
  unfold eSum
  rw [evS_sum, Finset.sum_eq_single b]
  · rw [if_pos hb, evS_tens]
    exact Finset.prod_eq_one fun i _ => h1 i
  · intro a _ hab
    split_ifs
    · rw [evS_tens]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
      exact Finset.prod_eq_zero (Finset.mem_univ i) (h0 i _ hi)
    · exact evS_zero _
  · intro h; exact absurd (Finset.mem_univ _) h
end Formalism.BasicNotions.Examples₂.NZ
