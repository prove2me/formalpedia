-- Prove2me | solution 1 for RamanujanPetersson.FourierA.naiveFourierTransform_isZero_of_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-11T20:08:16.520238+00:00
-- url     : https://prove2.me/submissions/e413ee74-f88d-4a33-baac-5214fc9698ef

import Mathlib
import Definitions.hex_74.hex_19.Def_RPLib_FX_FourA_001
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.FourierA

theorem solution
    (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
    [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
    (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
    (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    (G : EtSh Λ (A1 K)) (hG : IsLisse Λ G) (hGb : RamanujanPetersson.EtH2W.UpperNoFix K G 1)
    (q : ℕ) (hq : q ≠ 1) :
    IsZero ((((A1.cpt K).baseChange (A1.toSpecK K)).Rshriek Λ q).obj (lineSh Fq K Λ ψ 0 (γA K[X] X) G)) := by
  exact nft_isZero Fq K Λ ψ p l hl m (fun x => by rw [nsmul_eq_mul, hΛ, zero_mul]) G hG hGb q hq
