-- Prove2me | solution 1 for VehShare.SeqBounds.jensen_reward_le
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T18:41:52.042156+00:00
-- url     : https://prove2.me/submissions/e55d4ece-2570-4cbb-9c0b-312ee56c27cd

import Definitions.hex_62.hex_31.Def_VehShare_SeqBounds_Rs
import Definitions.hex_49.hex_39.Def_VehShare_SeqBounds_reward
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Ring

namespace VehShare.SeqBounds

/-- **Jensen step (4).**
Benjaafar, Shen, *Pricing in On-Demand (and One-Way) Vehicle Sharing Networks*, SSRN 3998297
(version of 2023-01-10), proof of Proposition 1, display (4), p. 6.

For every dynamic policy `q` and every probability vector `π` on the states,
`R(q, π) ≤ R_s(q̃)` with `q̃_ij = ∑_x π(x) q_ij(x)`, because `q ↦ q I_ij(q)` is concave on `[0, 1]`.

**Formalization Note.** Stationarity of `π` is not needed (a generalization); `π` is any probability
vector. -/
theorem _root_.solution (P : Instance) (K : ℕ) (q : Policy P K) (π : State P K → ℝ)
    (hπ0 : ∀ z, 0 ≤ π z) (hπ1 : ∑ z, π z = 1) :
    reward q π ≤ Rs P (fun i j => ∑ z, π z * q.1 z i j) := by
  classical
  unfold reward Rs
  conv_lhs => simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j hj
  have h := (P.concave i j).le_map_sum
    (t := Finset.univ) (w := π) (p := fun z => q.1 z i j)
    (fun z _ => hπ0 z) hπ1 (fun z _ => q.2.1 z i j)
  calc
    _ = P.Λ i j * ∑ z, π z * (q.1 z i j * P.I i j (q.1 z i j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z hz
      ring
    _ ≤ P.Λ i j * ((∑ z, π z * q.1 z i j) * P.I i j (∑ z, π z * q.1 z i j)) :=
      mul_le_mul_of_nonneg_left (by simpa only [smul_eq_mul] using h) (P.Λ_nonneg i j)
    _ = _ := by ring


end VehShare.SeqBounds
