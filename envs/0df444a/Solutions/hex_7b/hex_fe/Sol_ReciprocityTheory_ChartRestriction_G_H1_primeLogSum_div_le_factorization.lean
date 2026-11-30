-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.H1.primeLogSum_div_le_factorization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:54:17.971514+00:00
-- url     : https://prove2.me/submissions/cb1cc5f0-dccd-45a4-9bec-b36708f0d02b

import Definitions.hex_13.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ReducedBasisStatement
import Definitions.hex_25.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PrimeLogSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1
namespace ReciprocityTheory.ChartRestriction.G.H1
theorem _root_.solution (N p : ℕ) (hp : p.Prime) (hpN : p ≤ N) :
    N / p ≤ (N.factorial).factorization p := by
  have hlog : 0 < Nat.log p N := by
    first
    | exact Nat.log_pos hp.one_lt hpN
    | exact Nat.log_pos_iff.mpr ⟨hpN, hp.one_lt⟩
    | exact Nat.log_pos_iff.mpr ⟨hp.one_lt, hpN⟩
    | exact Nat.log_pos hpN hp.one_lt
  haveI := Fact.mk hp
  rw [Nat.factorization_def _ hp, padicValNat_factorial (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Finset.Ico 1 (Nat.log p N + 1) := by
    rw [Finset.mem_Ico]
    omega
  calc N / p = N / p ^ 1 := by rw [pow_one]
    _ ≤ ∑ i ∈ Finset.Ico 1 (Nat.log p N + 1), N / p ^ i :=
      Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
end ReciprocityTheory.ChartRestriction.G.H1
