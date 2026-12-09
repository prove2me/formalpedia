-- Prove2me | solution 1 for RamanujanPetersson.EtH2W.subsingleton_hc_two_affineLine_of_wildAtInfty
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:47:50.568643+00:00
-- url     : https://prove2.me/submissions/e42ee442-c860-4f26-b6f5-9bd91b77cebb

import Mathlib
import Definitions.hex_fb.hex_0d.Def_RPLib_FX_EtH2W_027
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W

theorem solution
    (Fq : Type) [Field Fq] [Fintype Fq] (k : Type) [Field k] [IsAlgClosed k] [Algebra Fq k]
    [Algebra.IsAlgebraic Fq k] {Λ : Type} [CommRing Λ] (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0)
    (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) (hW : WGen k G) :
    Subsingleton ((A1.cpt k).Hc Λ Set.univ G 2) := by
  haveI : CharP k (ringChar Fq) := charP_of_injective_algebraMap (algebraMap Fq k).injective _
  haveI : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq _⟩
  have hWI : WInf k G := wInf_of_wGen k (p := ringChar Fq) hl hΛ G hW
  exact ⟨fun a b => (hc2_eq_zero_of_wInf k Fq l hl m hΛ G hG hWI a).trans
    (hc2_eq_zero_of_wInf k Fq l hl m hΛ G hG hWI b).symm⟩
