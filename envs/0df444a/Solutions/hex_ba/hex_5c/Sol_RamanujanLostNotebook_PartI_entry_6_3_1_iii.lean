-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_6_3_1_iii
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T06:52:48.856075+00:00
-- url     : https://prove2.me/submissions/60f0196d-4ced-433d-9fdc-f4a37667ff4c

import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_60.hex_db.Def_RamanujanLostNotebook_PartI_ch06_ch6RegularCF
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_ba.hex_3a.Def_RNotes_P2M_PartI_entry_6_3_1_iii_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_6_3_1_iii`

Title: Representation iii of the g ratio.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.3.1, p. 159, eq. (iii).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (b l q : ℂ) (hq : ‖q‖ < 1) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) (hG : ch6G 0 b l q ≠ 0) (hreg : ch6RegularCF ((fun n => b + l * q ^ n)) (fun _ => 1 - b)) (hbsmall : ‖b‖ < 1) :
    Summable (ch6Term 0 b l q) ∧
    Summable (ch6Term 0 b (l * q) q) ∧
    ch6HasCF true 1 ((fun n => b + l * q ^ n)) (fun _ => 1 - b) (ch6G 0 b (l * q) q / ch6G 0 b l q) := by
  have hsum0 : Summable (ch6Term 0 b l q) :=
    (lemma_6_2_2_i 0 b l q hq hb).1
  have hsum1 : Summable (ch6Term 0 b (l * q) q) :=
    (lemma_6_2_2_i 0 b (l * q) q hq hb).1
  refine ⟨hsum0, hsum1, ?_⟩
  have ha := e631iiiX_lim b l q hq hb hbsmall
  have hd := e631iiiY_lim b l q hq hb hbsmall
  have h1b : (1:ℂ) + b ≠ 0 := by
    intro h
    have hb1 : b = -1 := by linear_combination h
    rw [hb1, norm_neg, norm_one] at hbsmall
    linarith
  have hT0ne : ch6G 0 b l q / (1+b) ≠ 0 := div_ne_zero hG h1b
  have hlim := hd.div ha hT0ne
  have hratio : (ch6G 0 b (l * q) q / (1+b)) / (ch6G 0 b l q / (1+b)) =
      ch6G 0 b (l * q) q / ch6G 0 b l q := by
    field_simp [h1b]
  rw [hratio] at hlim
  unfold ch6HasCF
  simp only [if_true, one_mul]
  constructor
  · exact ha.eventually_ne hT0ne
  · exact hlim
