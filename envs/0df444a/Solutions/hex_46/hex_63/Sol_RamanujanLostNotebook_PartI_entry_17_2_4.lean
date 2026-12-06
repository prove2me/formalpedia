-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_2_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:14:09.532561+00:00
-- url     : https://prove2.me/submissions/26d06fbf-c958-4c58-bf07-8a8e3973f798

import Definitions.hex_76.hex_c5.Def_RamanujanLostNotebook_PartI_ch17_ch17EtaQuotient
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_0b.hex_75.Def_RNotes_PartI_Chapter17_Entry_17_2_4
import Theorems.hex_3e.hex_ae.Thm_RamanujanLostNotebook_PartI_entry_17_2_11
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_2_4`

Title: Eta quotient identity at n=5.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.2.4, p. 377, eq. (17.2.15).
Follows from: theorem `RNotes.PartI.Chapter17.Entry_17_2_4.entry_17_2_4` (module `RNotes.PartI.Chapter17.Entry_17_2_4`), which proves statement `RNotes.PartI.Chapter17.e17204` of `RNotes.PartI.Chapter17.Statements` for all real parameters. Here u = set1u q and v = set1v q 5.
Difference: variable and domain. The node is stated for complex w with Re w < 0 (q = exp w); the rnote statement is for real q with 0 < q < 1 only, i.e. real negative w = Real.log q. The node for non-real w needs an extra analytic-continuation step (both sides holomorphic in w on Re w < 0, Euler products nonvanishing there, identity theorem) that rnote does not provide.
Difference: definitions. ch17EtaQuotient w a b c = eulerF (exp (a w)) / (exp (c w) * eulerF (exp (b w))) with complex eulerF q = qPochInf q q; rnote uses f q = (qPochhammerInfinity q q).re and real rpow q ^ c. For real w = Real.log q these are the same Euler product (real-valued at real arguments) and exp (c w) = q ^ c, so u and v are the complex casts of rnote's real u and v (unchecked in Lean).
Difference: none in the equation itself (same polynomial identity in u and v).
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (w : ℂ) (hw : w.re < 0) :
    let u : ℂ := ch17EtaQuotient w 1 5 (1 / 6);
    let v : ℂ := ch17EtaQuotient w 5 25 (5 / 6);
    (((((u * v) ^ 2) + ((5 / (u * v)) ^ 2)) + (5 * ((u * v) + (5 / (u * v))))) + 15) = ((v / u) ^ 3) := by
  exact RamanujanLostNotebook.PartI.entry_17_2_11 w hw
