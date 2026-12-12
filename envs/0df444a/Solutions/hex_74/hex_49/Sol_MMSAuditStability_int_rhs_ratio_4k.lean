-- Prove2me | solution 1 for MMSAuditStability.int_rhs_ratio_4k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:33:28.06031+00:00
-- url     : https://prove2.me/submissions/965eaef8-fe5f-4c3f-8ae6-c842037e364d

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE

open MMSAuditStability

theorem solution
    (k1 k2 k3 k4 k5 k6 k7 k8 e7 eU28 eBc eDc eU eW : Int)
    (hconst : k1 * (k2 * k2) * (k3 * (k3 * k3)) = k4 * (k5 * k6 * (k7 * k7) * (k8 * k8))) :
    (k1 * (e7 * ((k2 * eDc) * (k2 * eDc) * ((eU * eW) * (eU * eW))))) *
      ((k3 * (eU28 * eBc)) * ((k3 * (eU28 * eBc)) * (k3 * (eU28 * eBc))))
    = (k4 * (e7 * ((eU28 * (eU28 * eU28)) * (eBc * ((eDc * eDc) * ((eU * eU) * (eW * eW))))))) *
      (k5 * (k6 * ((k7 * eBc) * (k7 * eBc) * (k8 * k8)))) := by
  let M : Int := e7 * (eU28 * eU28 * eU28) * (eBc * eBc * eBc) * (eDc * eDc) * (eU * eU) * (eW * eW)
  have hL :
      (k1 * (e7 * ((k2 * eDc) * (k2 * eDc) * ((eU * eW) * (eU * eW))))) *
        ((k3 * (eU28 * eBc)) * ((k3 * (eU28 * eBc)) * (k3 * (eU28 * eBc))))
      = (k1 * (k2 * k2) * (k3 * (k3 * k3))) * M := by
    dsimp only [M]; ac_rfl
  have hR :
      (k4 * (e7 * ((eU28 * (eU28 * eU28)) * (eBc * ((eDc * eDc) * ((eU * eU) * (eW * eW))))))) *
        (k5 * (k6 * ((k7 * eBc) * (k7 * eBc) * (k8 * k8))))
      = (k4 * (k5 * k6 * (k7 * k7) * (k8 * k8))) * M := by
    dsimp only [M]; ac_rfl
  rw [hL, hR, hconst]
