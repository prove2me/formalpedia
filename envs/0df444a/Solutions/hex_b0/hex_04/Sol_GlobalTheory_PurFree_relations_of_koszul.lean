-- Prove2me | solution 1 for GlobalTheory.PurFree.relations_of_koszul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:05:33.372925+00:00
-- url     : https://prove2.me/submissions/f6abd49a-b14a-40e0-a8fc-9135fe84fe5f

import Mathlib
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_c8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeOfIsIntegrallyClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PurFree
namespace GlobalTheory.PurFree
theorem _root_.solution {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (x y : R)
    (hK : ∀ B C : M, x • B + y • C = 0 → ∃ w : M, B = y • w ∧ C = -(x • w))
    (n : ℕ) (e : Fin n → M) (he : Submodule.span R (Set.range e) = ⊤) (a : Fin n → R)
    (ha : ∑ i, a i • e i = 0) (hai : ∀ i, a i ∈ Ideal.span {x, y}) :
    ∃ b c : Fin n → R, ∑ i, b i • e i = 0 ∧ ∑ i, c i • e i = 0 ∧ a = x • b + y • c := by
  have hbc : ∀ i, ∃ p q : R, p * x + q * y = a i := fun i => Ideal.mem_span_pair.mp (hai i)
  choose b c hbc using hbc
  have hsum : x • (∑ i, b i • e i) + y • (∑ i, c i • e i) = 0 := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← ha]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, smul_smul, ← add_smul, ← hbc i, mul_comm x, mul_comm y]
  obtain ⟨w, hB, hC⟩ := hK _ _ hsum
  have hw : w ∈ Submodule.span R (Set.range e) := he ▸ Submodule.mem_top
  obtain ⟨d, hd⟩ := Submodule.mem_span_range_iff_exists_fun R |>.mp hw
  refine ⟨b - y • d, c + x • d, ?_, ?_, ?_⟩
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, Finset.sum_sub_distrib]
    rw [hB, ← hd, Finset.smul_sum]
    simp [mul_smul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib]
    rw [hC, ← hd, Finset.smul_sum]
    simp [mul_smul]
  · funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [← hbc i]
    ring
end GlobalTheory.PurFree
