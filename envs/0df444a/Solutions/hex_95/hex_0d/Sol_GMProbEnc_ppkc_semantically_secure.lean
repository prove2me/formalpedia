-- Prove2me | solution 1 for GMProbEnc.ppkc_semantically_secure
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T18:14:59.166272+00:00
-- url     : https://prove2.me/submissions/46b8d6a6-5d19-4710-a7a9-ab9dfb2e7598
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_22.hex_23.Def_GMProbEnc_Security
import Theorems.hex_45.hex_ae.Thm_GMProbEnc_theorem_5_1
import Theorems.hex_79.hex_ab.Thm_GMProbEnc_theorem_5_2

set_option autoImplicit false

open Polynomial

theorem solution (F : GMProbEnc.PredFamily) (σ : List Bool → List Bool)
    (hF : F.IsUTPWith σ) (Pk : GMProbEnc.MsgGen → GMProbEnc.PKC)
    (hPk : ∀ MG : GMProbEnc.MsgGen, MG.IsMG →
      (Pk MG).IsPKCFor F.idx MG ∧ (Pk MG).IsPPKC F σ) :
    GMProbEnc.SemSecure F.idx Pk := by
  exact GMProbEnc.theorem_5_2 F.idx Pk
    (fun MG hMG => (hPk MG hMG).1)
    (GMProbEnc.theorem_5_1 F σ hF Pk hPk)
