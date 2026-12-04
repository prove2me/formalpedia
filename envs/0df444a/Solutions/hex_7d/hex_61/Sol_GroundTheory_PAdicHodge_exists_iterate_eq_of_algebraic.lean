-- Prove2me | solution 1 for GroundTheory.PAdicHodge.exists_iterate_eq_of_algebraic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T17:01:39.564497+00:00
-- url     : https://prove2.me/submissions/8ab2fb38-ba06-4eff-867b-627ee6390228

import Mathlib
import Definitions.hex_2d.hex_07.Def_GroundTheory_PAdicHodge_WAKummerLog
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime]
namespace GroundTheory.PAdicHodge
theorem _root_.solution {R F : Type*} [CommRing R] [Field F] [Algebra ℚ_[p] R]
    [Algebra ℚ_[p] F] (ι : R →ₐ[ℚ_[p]] F) (hι : Function.Injective ι) (f : R →ₐ[ℚ_[p]] R) {μ : R}
    (hμ : IsAlgebraic ℚ_[p] (ι μ)) : ∃ n d, 0 < d ∧ f^[n + d] μ = f^[n] μ := by
  classical
  obtain ⟨P, hP0, hP⟩ := hμ
  have h0 : Polynomial.aeval μ P = 0 := hι (by rw [← Polynomial.aeval_algHom_apply, hP, map_zero])
  have hn : ∀ n, Polynomial.aeval (f^[n] μ) P = 0 := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => rw [Function.iterate_succ_apply', Polynomial.aeval_algHom_apply, ih, map_zero]
  have hmem : ∀ n, ι (f^[n] μ) ∈ (P.aroots F).toFinset := fun n => by
    rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
    exact ⟨hP0, by rw [Polynomial.aeval_algHom_apply, hn, map_zero]⟩
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨ι (f^[n] μ), hmem n⟩ : (P.aroots F).toFinset))
  have he' : f^[a] μ = f^[b] μ := hι (congrArg Subtype.val he)
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, b - a, by omega, by rw [Nat.add_sub_cancel' h.le]; exact he'.symm⟩
  · exact ⟨b, a - b, by omega, by rw [Nat.add_sub_cancel' h.le]; exact he'⟩
end GroundTheory.PAdicHodge
