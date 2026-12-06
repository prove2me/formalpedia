-- Prove2me | solution 1 for ssc_pad_csp
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:13.593002+00:00
-- url     : https://prove2.me/submissions/112fc6f5-f84e-48e6-8ca7-266e65119530

import Definitions.hex_26.hex_99.Def_SscCsp


theorem solution {n p e : ℕ} (k : ℕ) (I : Ssc.IncidenceCsp n p e) :
    Ssc.CspSat (Ssc.padCsp k I) ↔ Ssc.CspSat I := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨fun v => a (v.castAdd k),ha⟩
  · rintro ⟨a,ha⟩
    let extend := fun v : Fin (n+k) => if h : v.val < n then a ⟨v.val,h⟩ else false
    have agrees (v : Fin n) : extend (v.castAdd k) = a v := by simp [extend, v.isLt]
    refine ⟨extend, fun j => ?_⟩
    change Ssc.circuitEval (I.program j) ((Ssc.rightEdges (Ssc.incidenceNetwork I) j).map
      (fun i => extend ((I.endpoints i).1.castAdd k))) = true
    simpa only [agrees] using ha j
