-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_prod_ind_84ba49594bc3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:58:46.764554+00:00
-- url     : https://prove2.me/submissions/72cae98d-e0b5-4e3b-a516-028330ff3962

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_56.hex_61.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowV
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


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
open Formalism.BasicNotions MvPolynomial
variable {Lt : Type} (N0 N1 : ℕ) (l : ℕ) [Fact l.Prime]
open Classical
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution {σ : Type} (t : σ → ℂ_[l]) (ht : ∀ k, t k = 0 ∨ t k = 1) (μ : σ →₀ ℕ) :
    (μ.prod fun k e => t k ^ e) = if ∀ k ∈ μ.support, t k = 1 then 1 else 0 := by
  split_ifs with h
  · exact Finset.prod_eq_one fun k hk => by show t k ^ μ k = 1; rw [h k hk, one_pow]
  · push Not at h
    obtain ⟨k, hk, hne⟩ := h
    have h0 : t k = 0 := (ht k).resolve_right hne
    exact Finset.prod_eq_zero hk (by show t k ^ μ k = 0; rw [h0, zero_pow (Finsupp.mem_support_iff.mp hk)])
end Formalism.BasicNotions.Examples₂.NZ
