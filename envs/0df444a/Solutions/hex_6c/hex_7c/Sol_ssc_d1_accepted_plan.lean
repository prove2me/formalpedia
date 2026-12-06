-- Prove2me | solution 1 for ssc_d1_accepted_plan
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:53.717128+00:00
-- url     : https://prove2.me/submissions/14964a79-2513-40c3-b607-d2feb91b01bd

import Definitions.hex_ed.hex_95.Def_SscGreedySchedule
import Theorems.hex_8c.hex_8e.Thm_ssc_d1_integer_degree


theorem solution {A : Type} (s depth : ℕ) (G : Ssc.D1.PortNetwork A) (P : Ssc.D1.CallPlacement G)
    (ran : Ssc.D1.greedySchedule s depth G=some P) : P.Quantitative s depth := by
  dsimp only [Ssc.D1.greedySchedule] at ran
  split at ran
  · split at ran
    · split at ran
      · rename_i checks
        obtain rfl := Option.some.inj ran
        obtain ⟨_,_,_,_,_,_,_,_,volume,small,shrink⟩ := checks
        refine ⟨rfl,rfl,(ssc_d1_integer_degree s).1,?_,small,shrink⟩
        let a := Ssc.D1.packetLogSize (Nat.clog 2 s) depth
        change Fintype.card (Fin (Ssc.D1.packetCopies G.edges a) × Ssc.D1.Labels a 64)*2^a≤3*G.edges
        simpa [Ssc.D1.Labels,Fintype.card_fun] using volume
      · cases ran
    · cases ran
  · cases ran
