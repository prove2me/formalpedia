-- Prove2me | solution 1 for NonTracialAsymmetricBsm.thm29_wf4_short_shell_and_tricritical_71_72
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:25:44.709439+00:00
-- url     : https://prove2.me/submissions/cfc7e9e2-338c-433c-8a6a-c65525e8e36c

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ
import Theorems.hex_a2.hex_e4.Thm_NonTracialAsymmetricBsm_int_mul_nonneg
import Theorems.hex_2b.hex_e4.Thm_NonTracialAsymmetricBsm_int_mul_pos

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution (beN alN D : Int)
    (hbe : 0 < beN) (hal : beN ≤ alN) (hD : 0 < D) :
    0 < wf4VecDetHom beN alN D ∧
    0 < 14 * beN * alN ^ 2 - 6 * beN ^ 2 * alN + 15 * beN * alN * D + 18 * alN * D ^ 2 - 6 * beN * D ^ 2 + 15 * D ^ 3 ∧
    (5 * alN ≤ 6 * D → 0 < wf4TrivDetHom beN alN D) ∧
    (2592 * beN - 2556 * alN = 36 * (72 * beN - 71 * alN)) := by
  have halpos : 0 < alN := by omega
  have hb2 : 0 < beN * beN := int_mul_pos hbe hbe
  have ha2 : 0 < alN * alN := int_mul_pos halpos halpos
  have hD2 : 0 < D * D := int_mul_pos hD hD
  have hD3 : 0 < (D * D) * D := int_mul_pos hD2 hD
  have hD4 : 0 < (D * D) * (D * D) := int_mul_pos hD2 hD2
  have hD5 : 0 < ((D * D) * (D * D)) * D := int_mul_pos hD4 hD
  have hD6 : 0 < ((D * D) * (D * D)) * (D * D) := int_mul_pos hD4 hD2
  have hba : 0 < beN * alN := int_mul_pos hbe halpos
  have hb2a2 : 0 < (beN * beN) * (alN * alN) := int_mul_pos hb2 ha2
  have hb2a : 0 < (beN * beN) * alN := int_mul_pos hb2 halpos
  have hbaD : 0 < (beN * alN) * D := int_mul_pos hba hD
  have hb2aD : 0 < ((beN * beN) * alN) * D := int_mul_pos hb2a hD
  have hbaD2 : 0 < (beN * alN) * (D * D) := int_mul_pos hba hD2
  have h1 : 0 < wf4VecDetHom beN alN D := by
    have t1 : 0 < ((beN * beN) * (alN * alN)) * (52 * alN - 36 * beN) := int_mul_pos hb2a2 (by omega)
    have t2 : 0 < (((beN * beN) * alN) * D) * (108 * alN - 48 * beN) := int_mul_pos hb2aD (by omega)
    have t3 : 0 < ((beN * alN) * (D * D)) * (121 * alN - 21 * beN) := int_mul_pos hbaD2 (by omega)
    have t4 : 0 < (beN * ((D * D) * D)) * (163 * alN - 48 * beN) := int_mul_pos (int_mul_pos hbe hD3) (by omega)
    have t5 : 0 < (27 * beN + 63 * alN + 35 * D) * ((D * D) * (D * D)) := int_mul_pos (by omega) hD4
    have hrew : wf4VecDetHom beN alN D =
        ((beN * beN) * (alN * alN)) * (52 * alN - 36 * beN)
        + (((beN * beN) * alN) * D) * (108 * alN - 48 * beN)
        + ((beN * alN) * (D * D)) * (121 * alN - 21 * beN)
        + (beN * ((D * D) * D)) * (163 * alN - 48 * beN)
        + (27 * beN + 63 * alN + 35 * D) * ((D * D) * (D * D)) := by
      unfold wf4VecDetHom; grind
    omega
  have h2 : 0 < 14 * beN * alN ^ 2 - 6 * beN ^ 2 * alN + 15 * beN * alN * D + 18 * alN * D ^ 2 - 6 * beN * D ^ 2 + 15 * D ^ 3 := by
    have s1 : 0 < (beN * alN) * (14 * alN - 6 * beN) := int_mul_pos hba (by omega)
    have s2 : 0 < (18 * alN - 6 * beN + 15 * D) * (D * D) := int_mul_pos (by omega) hD2
    have hrew : 14 * beN * alN ^ 2 - 6 * beN ^ 2 * alN + 15 * beN * alN * D + 18 * alN * D ^ 2 - 6 * beN * D ^ 2 + 15 * D ^ 3 =
        (beN * alN) * (14 * alN - 6 * beN) + 15 * ((beN * alN) * D) + (18 * alN - 6 * beN + 15 * D) * (D * D) := by grind
    omega
  refine ⟨h1, h2, ?_, by grind⟩
  intro hbound
  -- For 5*alN <= 6*D:
  --   7560 * D^2 - 2556 * alN^2: 25*(7560 D^2 - 2556 alN^2) = 96984 D^2 + 2556*(6D - 5 alN)*(6D + 5 alN) > 0!
  --   8100 * D - 3387 * alN: 5*(8100 D - 3387 alN) = 20178 D + 3387*(6D - 5 alN) > 0!
  have hgap : 0 ≤ 6 * D - 5 * alN := by omega
  have hq1 : 0 < 7560 * (D * D) - 2556 * (alN * alN) := by
    have hg : 0 ≤ (6 * D - 5 * alN) * (6 * D + 5 * alN) := int_mul_nonneg hgap (by omega)
    have h25 : 25 * (7560 * (D * D) - 2556 * (alN * alN)) =
        96984 * (D * D) + 2556 * ((6 * D - 5 * alN) * (6 * D + 5 * alN)) := by grind
    omega
  have hq2 : 0 < 8100 * D - 3387 * alN := by omega
  have hb3 : 0 < (beN * beN) * beN := int_mul_pos hb2 hbe
  have hb4 : 0 < (beN * beN) * (beN * beN) := int_mul_pos hb2 hb2
  have ha3 : 0 < (alN * alN) * alN := int_mul_pos ha2 halpos
  have p1 : 0 < ((beN * beN) * beN) * (alN * alN) * (7560 * (D * D) - 2556 * (alN * alN)) :=
    int_mul_pos (int_mul_pos hb3 ha2) hq1
  have p2 : 0 < ((beN * beN) * (alN * alN)) * (D * D) * (8100 * D - 3387 * alN) :=
    int_mul_pos (int_mul_pos hb2a2 hD2) hq2
  have p3 : 0 < ((beN * beN) * (beN * beN)) * ((alN * alN) * alN) := int_mul_pos hb4 ha3
  have p4 : 0 < ((beN * beN) * (beN * beN)) * (alN * alN) * D := int_mul_pos (int_mul_pos hb4 ha2) hD
  have p5 : 0 < ((beN * beN) * beN) * ((alN * alN) * alN) * D := int_mul_pos (int_mul_pos hb3 ha3) hD
  have p6 : 0 < ((beN * beN) * beN) * alN * ((D * D) * D) := int_mul_pos (int_mul_pos hb3 halpos) hD3
  have p7 : 0 < (beN * beN) * alN * ((D * D) * (D * D)) := int_mul_pos hb2a hD4
  have p8 : 0 < (beN * beN) * (((D * D) * (D * D)) * D) := int_mul_pos hb2 hD5
  have p9 : 0 < beN * (alN * alN) * ((D * D) * (D * D)) := int_mul_pos (int_mul_pos hbe ha2) hD4
  have p10 : 0 < (beN * alN) * (((D * D) * (D * D)) * D) := int_mul_pos hba hD5
  have p11 : 0 < (222 * beN + 666 * alN) * (((D * D) * (D * D)) * (D * D)) := int_mul_pos (by omega) hD6
  have hrew : wf4TrivDetHom beN alN D =
      (((beN * beN) * beN) * (alN * alN)) * (7560 * (D * D) - 2556 * (alN * alN))
      + (((beN * beN) * (alN * alN)) * (D * D)) * (8100 * D - 3387 * alN)
      + 2592 * (((beN * beN) * (beN * beN)) * ((alN * alN) * alN))
      + 2592 * ((((beN * beN) * (beN * beN)) * (alN * alN)) * D)
      + 4356 * ((((beN * beN) * beN) * ((alN * alN) * alN)) * D)
      + 3456 * ((((beN * beN) * beN) * alN) * ((D * D) * D))
      + 3462 * (((beN * beN) * alN) * ((D * D) * (D * D)))
      + 864 * ((beN * beN) * (((D * D) * (D * D)) * D))
      + 683 * ((beN * (alN * alN)) * ((D * D) * (D * D)))
      + 2592 * ((beN * alN) * (((D * D) * (D * D)) * D))
      + (222 * beN + 666 * alN) * (((D * D) * (D * D)) * (D * D)) := by
    unfold wf4TrivDetHom; grind
  omega
