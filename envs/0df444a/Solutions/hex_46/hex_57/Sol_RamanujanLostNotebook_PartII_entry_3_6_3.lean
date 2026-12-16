-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_3_6_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:59:07.225944+00:00
-- url     : https://prove2.me/submissions/afc68004-0f12-4c47-ad71-b123f0642cef

import Definitions.hex_29.hex_cd.Def_RamanujanLostNotebook_PartII_ch03_ch03FourthRoot
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_5a.hex_de.Def_RNotes_P2M_PartII_entry_3_6_3_aux
import Definitions.hex_4f.hex_56.Def_RNotes_PartII_Chapter03_Entry_3_6_3
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_3_6_3`

Title: Coherent fourth-root bilateral convolution.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.6.3, p. 76, eq. (3.6.3).
Follows from: `RNotes.PartII.Chapter03.Entry_3_6_3.relationToSource`. rnote proves the printed identity for any fourth root r with r^4 = q, under a != 0 and ordinary regularity (b != 0 and nonvanishing of the two finite denominator families), which are the node's hypotheses. rnote's right side uses the same four series as the node; the node picks the fourth root as ch03FourthRoot q.
Difference: The node fixes the root as ch03FourthRoot q (exp(log q / 4), and 0 at q = 0); applying rnote needs r := ch03FourthRoot q and the fact r^4 = q, which is not in rnote and must be proved for the platform's definition.
Difference: The node's theta term a^z * root^(z^2) is rnote's FTerm root a z up to commuting the factors.
Difference: Summability of the four right-hand literal series is not exported (only the denominator-free corrected terms have oddPositiveTerm_summable etc.); sourceThetaTerm_summable and sourceEulerTerm_summable cover the two left factors.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q a b : ℂ) (hq : ‖q‖ < 1)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hfin : ∀ n : ℕ, qPoch (b * q) q n ≠ 0 ∧ qPoch (b * (ch03FourthRoot q) ^ 2) q n ≠ 0) :
    Summable (fun z : ℤ => ((a ^ (z)) * ((ch03FourthRoot q) ^ (z^2)))) ∧
    Summable (fun m : ℕ => ((((((-1 : ℂ) ^ (m)) * (a ^ (m))) * (b ^ (m))) * ((ch03FourthRoot q) ^ (m^2))) / (qPoch q q (m)))) ∧
    Summable (fun n : ℕ => ((q ^ (n^2+n)) / ((a ^ (2*n)) * (qPoch (b * q) q (n))))) ∧
    Summable (fun n : ℕ => ((((((-1 : ℂ) ^ (n+1)) * (a ^ (2*(n+1)))) * (b ^ (n+1))) * (q ^ (n*(n+1)/2))) * (qPoch ((1 : ℂ) / b) q (n+1)))) ∧
    Summable (fun n : ℕ => ((q ^ ((n+1)^2)) / ((a ^ (2*(n+1))) * (qPoch (b * ((ch03FourthRoot q) ^ (2))) q (n+1))))) ∧
    Summable (fun n : ℕ => ((((((-1 : ℂ) ^ (n)) * (a ^ (2*n))) * (b ^ (n))) * ((ch03FourthRoot q) ^ (2*n^2))) * (qPoch (((ch03FourthRoot q) ^ (2)) / b) q (n)))) ∧
    ((∑' z : ℤ, ((a ^ (z)) * ((ch03FourthRoot q) ^ (z^2)))) * (∑' m : ℕ, ((((((-1 : ℂ) ^ (m)) * (a ^ (m))) * (b ^ (m))) * ((ch03FourthRoot q) ^ (m^2))) / (qPoch q q (m))))) =
      (((qPochInf (b * q) q) * ((((ch03FourthRoot q) / a) * (∑' n : ℕ, ((q ^ (n^2+n)) / ((a ^ (2*n)) * (qPoch (b * q) q (n)))))) + (((ch03FourthRoot q) / a) * (∑' n : ℕ, ((((((-1 : ℂ) ^ (n+1)) * (a ^ (2*(n+1)))) * (b ^ (n+1))) * (q ^ (n*(n+1)/2))) * (qPoch ((1 : ℂ) / b) q (n+1))))))) + ((qPochInf (b * ((ch03FourthRoot q) ^ (2))) q) * ((∑' n : ℕ, ((q ^ ((n+1)^2)) / ((a ^ (2*(n+1))) * (qPoch (b * ((ch03FourthRoot q) ^ (2))) q (n+1))))) + (∑' n : ℕ,
          ((((((-1 : ℂ) ^ (n)) * (a ^ (2*n))) * (b ^ (n))) * ((ch03FourthRoot q) ^ (2*n^2))) * (qPoch (((ch03FourthRoot q) ^ (2)) / b) q (n))))))) := by
  exact ⟨theta_summable_363 q a hq, euler_summable_363 q a b hq,
    oddPositive_summable_363 q a b hq hfin, oddNegative_summable_363 q a b hq,
    evenPositive_summable_363 q a b hq hfin, evenNegative_summable_363 q a b hq,
    identity_363 q a b hq ha hb hfin⟩
