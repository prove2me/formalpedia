-- Prove2me | solution 1 for BS2_b3ba934b_Cert_16_RawOther2
-- status  : ACCEPTED   (prove)
-- author  : @yousofy
-- created : 2026-10-27T20:36:33.107193+00:00
-- url     : https://prove2.me/submissions/6079b041-82a6-4b39-9e3a-df592f59ad76

import Definitions.hex_6c.hex_2b.Def_BS2_b3ba934b_Endpoint16NumericData
import Definitions.hex_fa.hex_03.Def_BS2_b3ba934b_Endpoint16RawData
import Definitions.hex_fb.hex_40.Def_BS2_b3ba934b_Endpoint16RawOther2
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
open ThreeBoundNumeric ThreeBoundFullProfile
open ThreeBoundMinmaxNumeric ThreeBoundMinmaxNumeric.Endpoint16

theorem solution :
    (∀ i j : Fin 16, i≤j →
    ((recipe 2 j).tolerance=0 ∨ 3≤(recipe 2 j).tolerance) →
    (ThreeBoundMinmaxA.rawAExpr 16 caps records (recipe 2 i) (recipe 2 j)).eval profile2≤rawProfile2 (.a i j)) ∧
    (∀ (ha : ∀ i j : Fin 16, i≤j →
      (ThreeBoundMinmaxA.rawAExpr 16 caps records (recipe 2 i) (recipe 2 j)).eval profile2≤rawProfile2 (.a i j)),
∀ coord : Coord 16, valid coord → raw 2 profile2 coord≤rawProfile2 coord) := by
  exact ⟨ThreeBoundMinmaxNumeric.Endpoint16.ordinaryA_checked2, ThreeBoundMinmaxNumeric.Endpoint16.raw_numerical_of_A2⟩
