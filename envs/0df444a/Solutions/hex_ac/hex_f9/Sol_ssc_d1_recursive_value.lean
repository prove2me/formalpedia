-- Prove2me | solution 1 for ssc_d1_recursive_value
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:26.275312+00:00
-- url     : https://prove2.me/submissions/e339f3b3-0844-412d-83ea-ffcb5c9be8d9

import Theorems.hex_3d.hex_19.Thm_ssc_d1_recursive_internal


theorem solution {f : Polynomial ℤ} (mon : f.Monic) (degree : 0<f.natDegree) (irr : Irreducible (f.map (Int.castRingHom (ZMod 2))))
    (ell : ℕ) (hell : 0<ell)
    (schedule : ℕ → (G : Ssc.D1.PortNetwork (Ssc.D1.integralTower f ell)) → Option (Ssc.D1.CallPlacement G))
    (depth : ℕ) (G : Ssc.D1.PortNetwork (Ssc.D1.integralTower f ell)) (p : ℕ) :
    Ssc.D1.evaluateTree mon ell schedule depth G p=Ssc.D1.towerTransfer (Ssc.D1.residueHom p) f ell G.value := by
  induction G using (measure (fun G : Ssc.D1.PortNetwork (Ssc.D1.integralTower f ell) => G.edges)).wf.induction generalizing depth p with
  | h G ih =>
    rw [Ssc.D1.evaluateTree]
    split
    · rfl
    · rename_i P chosen
      split
      · rename_i condition
        exact ssc_d1_recursive_internal mon degree irr ell p hell condition.1 G P condition.2 _
          (fun H smaller v => ih H smaller (depth+1) v)
      · rfl
