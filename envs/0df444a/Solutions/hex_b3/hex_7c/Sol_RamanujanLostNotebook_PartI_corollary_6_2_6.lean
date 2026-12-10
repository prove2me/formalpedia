-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.corollary_6_2_6
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:33:17.917988+00:00
-- url     : https://prove2.me/submissions/ba38033e-f3d3-43f8-a105-7befda98aec3

import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_6_2_6`

Title: Special continued fraction 6.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Corollary 6.2.6, p. 153, unnumbered.
Follows from: `RNotes.PartI.Chapter03.RRThetaBridge.F_eq_rrUnitC`. This is the Rogers-Ramanujan continued fraction 1/(1+q/(1+q^2/(1+...))): rnote proves for ‖q‖<1 that the approximants `Fapprox q n = 1/cfTail q n 0` converge (`RNotes.PartI.Chapter03.RRConvergentBridge.Fapprox_tendsto_H_div_G`, module RNotes.PartI.Chapter03.RRConvergentBridge) to H/G, and `F_eq_rrUnitC` gives F q = rrUnitC q = (poch q (q^5) * poch (q^4) (q^5)) / (poch (q^2) (q^5) * poch (q^3)
(q^5)), exactly the node's value (product forms of G, H from `Chapter03.Entry_3_2_2.entry_3_2_2`). Not in Chapter06 (not formalized there). Confidence medium: same mathematics, different continued-fraction encoding.
Difference: Continued-fraction encoding: platform `ch6HasCF true 1 (n -> q^n) (fun _ => 1) v` uses forward continuants A_n,B_n, the reciprocal orientation, early poles allowed and eventual nonvanishing of the actual denominator; rnote uses the backward nested totalized tail `cfTail` and `F q = limUnder atTop (Fapprox q)`, plus a separate convergence theorem.
Difference: rnote relates the two on the regular locus: forward continuant `K` with `cfTail_eq_continuant_of_regular`, `Fapprox_eq_schur_of_regular`, and shows eventual regularity (`exists_regular_depth`, `eventually_Fapprox_eq_schur`); the translation to `ch6HasCF` (forward continuants, eventual nonzero denominator) is not stated in rnote.
Difference: Value: rnote `poch a b` vs platform `qPochInf a b` (same infinite product (a;b)_inf); the quotient has the same shape (q;q^5)(q^4;q^5)/((q^2;q^5)(q^3;q^5)).
Difference: Domain is the same open disk ‖q‖<1, including q=0 (rnote handles q=0 separately).
-/
namespace RamanujanLostNotebook.PartI
open Filter Topology
open RNotes.PartI.Chapter03.RRConvergentBridge
open RNotes.PartI.Chapter03.RRThetaBridge

-- At depth n+1 all four coordinates have an ordinary K index.
-- The depth-zero B predecessor is exceptional (zero rather than K 0).
private lemma c626_state (q : ℂ) (n : ℕ) :
    ch6Continuants (fun j => q^j) (fun _ => 1) (n+1) =
      ((K q 0 (n+1), K q 0 (n+2)),
        (K q 1 n, K q 1 (n+1))) := by
  induction n with
  | zero =>
    have hk : K q 0 2 = 1+q := by
      have h := K_step q 0 0
      change K q 0 2 = K q 0 1+q^(1:ℕ)*K q 0 0 at h
      simpa only [K_zero,K_one,pow_one,mul_one] using h
    change ((1, 1*1+q^(1:ℕ)*1), (1, 1*1+q^(1:ℕ)*0)) =
      ((K q 0 1, K q 0 2), (K q 1 0, K q 1 1))
    simp only [hk,K_zero,K_one,pow_one,one_mul,mul_one,mul_zero,add_zero]
  | succ n ih =>
    have hA : K q 0 (n+3) =
        K q 0 (n+2)+q^(n+2)*K q 0 (n+1) := by
      simpa only [Nat.zero_add, show n+1+2=n+3 by omega,
        show n+1+1=n+2 by omega] using K_step q 0 (n+1)
    have hB : K q 1 (n+2) =
        K q 1 (n+1)+q^(n+2)*K q 1 n := by
      simpa only [show 1+n+1=n+2 by omega] using K_step q 1 n
    change (((ch6Continuants (fun j => q^j) (fun _ => 1) (n+1)).1.2,
        1*(ch6Continuants (fun j => q^j) (fun _ => 1) (n+1)).1.2+
          q^(n+2)*(ch6Continuants (fun j => q^j) (fun _ => 1) (n+1)).1.1),
        ((ch6Continuants (fun j => q^j) (fun _ => 1) (n+1)).2.2,
        1*(ch6Continuants (fun j => q^j) (fun _ => 1) (n+1)).2.2+
          q^(n+2)*(ch6Continuants (fun j => q^j) (fun _ => 1) (n+1)).2.1)) =
      ((K q 0 (n+2), K q 0 (n+3)), (K q 1 (n+1), K q 1 (n+2)))
    rw [ih]
    change ((K q 0 (n+2), 1*K q 0 (n+2)+q^(n+2)*K q 0 (n+1)),
        (K q 1 (n+1), 1*K q 1 (n+1)+q^(n+2)*K q 1 n)) =
      ((K q 0 (n+2), K q 0 (n+3)), (K q 1 (n+1), K q 1 (n+2)))
    simp only [hA,hB,one_mul]

private lemma c626_exact (q : ℂ) (n : ℕ) :
    (ch6Continuants (fun j => q^j) (fun _ => 1) n).1.2 = K q 0 (n+1) ∧
    (ch6Continuants (fun j => q^j) (fun _ => 1) n).2.2 = K q 1 n := by
  cases n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n =>
    rw [c626_state q n]
    exact ⟨rfl,rfl⟩

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter Topology
open RNotes.PartI.Chapter03.RRConvergentBridge
open RNotes.PartI.Chapter03.RRThetaBridge
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    ch6HasCF true 1 ((fun n => q ^ n)) (fun _ => 1)
      (qPochInf q (q ^ 5) * qPochInf (q ^ 4) (q ^ 5) / (qPochInf (q ^ 2) (q ^ 5) * qPochInf (q ^ 3) (q ^ 5))) := by
  unfold ch6HasCF
  simp only [if_true,one_mul]
  constructor
  · filter_upwards [eventually_TailRegular q hq] with n hn
    rw [(c626_exact q n).1]
    exact TailRegular.head hn
  · change Tendsto
      (fun n : ℕ => (ch6Continuants (fun j => q^j) (fun _ => 1) n).2.2 /
        (ch6Continuants (fun j => q^j) (fun _ => 1) n).1.2)
      atTop (nhds (rrUnitC q))
    have hA (n : ℕ) :
        (ch6Continuants (fun j => q^j) (fun _ => 1) n).1.2 = K q 0 (n+1) :=
      (c626_exact q n).1
    have hB (n : ℕ) :
        (ch6Continuants (fun j => q^j) (fun _ => 1) n).2.2 = K q 1 n :=
      (c626_exact q n).2
    simp only [hA,hB,K_eq_rrPoly,K_eq_rrPolyH]
    have h := schur_quotient_tendsto q hq
    rw [H_div_G_eq_rrUnitC q hq] at h
    exact h
