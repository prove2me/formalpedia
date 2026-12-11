-- Prove2me | solution 1 for NonAbelianADERicciChasms.k3_det4_eq_ordered
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:49:45.371591+00:00
-- url     : https://prove2.me/submissions/deb528b9-7f93-415c-9258-0ba081edd46f

import Definitions.hex_f9.hex_0d.Def_NonAbelianADERicciChasms_9H3T5C

open NonAbelianADERicciChasms

theorem solution (a b c : Int) :
    k3_qa2 (c + b + a) (c + b) c * k3_qc2 (c + b + a) (c + b) c
      - k3_qb2 (c + b + a) (c + b) c * k3_qb2 (c + b + a) (c + b) c
    = k3_det4_ordered a b c := by
  unfold k3_qa2 k3_qb2 k3_qc2 k3_det4_ordered
  grind
