-- Prove2me | solution 1 for RamanujanPetersson.FibBoundB.exists_line_map_pi1geo_eq
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T18:19:37.320706+00:00
-- url     : https://prove2.me/submissions/ecf5c777-5bea-4773-92d1-15f1129699a7

import Mathlib
import Definitions.hex_ff.hex_37.Def_RPLib_FX_FibB_007
set_option autoImplicit false

open Polynomial
open RamanujanPetersson RamanujanPetersson.CurveCoh RamanujanPetersson.FibBoundB

theorem solution
    (p : ℕ) [Fact p.Prime] (Fq : Type) [Field Fq] [Fintype Fq] [CharP Fq p] (G : Type) [Group G]
    (ρ : Pi1 Fq[X][X] (FractionRing Fq[X][X]) →* G)
    (hρ : IsOpen (ρ.ker : Set (Pi1 Fq[X][X] (FractionRing Fq[X][X])))) :
    ∃ (k' : Type) (_ : Field k') (_ : Fintype k') (_ : Algebra Fq k') (s : k')
      (w : proChart Fq[X][X] (FractionRing Fq[X][X]) Fq[X][X] →+* proChart k'[X] (RatFunc k') k'[X])
      (i : Pi1 k'[X] (RatFunc k') →* Pi1 Fq[X][X] (FractionRing Fq[X][X])),
      (∀ a : Fq[X][X], w (algebraMap Fq[X][X] _ a) =
        algebraMap k'[X] _ (eval₂ (eval₂RingHom (C.comp (algebraMap Fq k')) (C s * X)) X a)) ∧
      (∀ (σ : Pi1 k'[X] (RatFunc k')) (b : proChart Fq[X][X] (FractionRing Fq[X][X]) Fq[X][X]),
        w (i σ • b) = σ • w b) ∧
      (pi1geo k'[X] (RatFunc k') p).map (ρ.comp i) =
        (pi1geo Fq[X][X] (FractionRing Fq[X][X]) p).map ρ := by
  obtain ⟨D⟩ := RamanujanPetersson.FibBoundB.exists_goodLineData p Fq ρ hρ
  refine ⟨D.k', D.fld, D.fin, D.algk, D.s, D.w, RamanujanPetersson.EtArithB3.iStar D.w D.hw, fun a => ?_,
    RamanujanPetersson.EtArithB3.iStar_spec D.w D.hw, D.image_eq⟩
  rw [D.hw a, D.alg_eq]
  rfl
