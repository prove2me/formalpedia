-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.dig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:03:15.484864+00:00
-- url     : https://prove2.me/submissions/f19d4495-3e2a-4b39-b7a5-963c953146a2

import Definitions.hex_46.hex_b9.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigDef
import Definitions.hex_ae.hex_a8.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigShift
import Definitions.hex_46.hex_92.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigCover
import Definitions.hex_6c.hex_99.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigTot
import Definitions.hex_e3.hex_9d.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigMain
import Theorems.hex_49.hex_f9.Thm_DiscreteGroups_sglob_DzDig_N_eq
import Theorems.hex_7b.hex_b4.Thm_DiscreteGroups_sglob_DzDig_N_pos
import Theorems.hex_ee.hex_a8.Thm_DiscreteGroups_sglob_DzDig_ee_eq
import Theorems.hex_29.hex_65.Thm_DiscreteGroups_sglob_DzDig_ee_pos
import Theorems.hex_cf.hex_df.Thm_DiscreteGroups_sglob_DzDig_match_of_hyp
import Theorems.hex_e4.hex_28.Thm_DiscreteGroups_sglob_DzDig_totient_le
import Theorems.hex_f0.hex_18.Thm_DiscreteGroups_sglob_DzDig_two_n_N_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution : Dig := by
  intro p n hp hn h16 k k' _ _ H
  have hp2 := hp.two_le
  have hn1 : 1 ≤ n := by omega
  have hee := DzDig.ee_eq (n := n) hp2
  have hN := DzDig.N_eq (n := n) hp2
  have he := DzDig.ee_pos (p := p) hn1
  have hNpos := DzDig.N_pos hp2 hn1
  by_contra hno
  push_neg at hno
  have hm : ∀ u < p ^ n - 1, (p ^ n - 1).Coprime u → ∃ j < n,
      p ^ j * (u * k % (p ^ n - 1)) % (p ^ n - 1) / DzDig.ee p n
        = u * k' % (p ^ n - 1) / DzDig.ee p n := by
    intro u _ hu
    apply DzDig.match_of_hyp hp2 hn1
    intro b
    have := H u b (Nat.coprime_comm.mp hu)
    rw [hee] at this
    exact this
  have htot := DzDig.totient_le hNpos he (fun j _ => hno j) hm
  have hineq := DzDig.two_n_N_lt hp hn h16
  have h2 : (p - 1) * (2 * n * DzDig.ee p n) < (p - 1) * (p ^ n - 1).totient :=
    calc (p - 1) * (2 * n * DzDig.ee p n) = 2 * n * ((p - 1) * DzDig.ee p n) := by ring
      _ = 2 * n * (p ^ n - 1) := by rw [hN]
      _ < _ := hineq
  have h3 := (Nat.mul_lt_mul_left (by omega : 0 < p - 1)).mp h2
  have h5 : n * (2 * (DzDig.ee p n - 1)) ≤ 2 * n * DzDig.ee p n :=
    calc n * (2 * (DzDig.ee p n - 1)) ≤ n * (2 * DzDig.ee p n) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * n * DzDig.ee p n := by ring
  exact absurd (lt_of_lt_of_le h3 (htot.trans h5)) (lt_irrefl _)
end DiscreteGroups.sglob.DzType
