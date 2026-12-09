-- Prove2me | solution 1 for RamanujanPetersson.Lisse2D.isLisse_rshriek_lpsi_trinomial
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T20:34:29.439041+00:00
-- url     : https://prove2.me/submissions/c2f2fc97-db61-473d-a68e-d4be7c97aa64

import Mathlib
import Definitions.hex_3d.hex_43.Def_RPLib_FX_Lisse2D_181

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtFinite RamanujanPetersson.EtOrth
  RamanujanPetersson.Lisse2D

theorem solution
    (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
    [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [Finite Λ]
    (l : ℕ) (hl : l.Prime) (hlK : (l : K) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    (lam : Λ) (hlam : IsLocalRing.maximalIdeal Λ = Ideal.span {lam})
    (ψ : AddChar Fq Λ) (hψ : ∃ a, IsUnit (ψ a - 1))
    (N e : ℕ) (hN : 1 < N) (he : e < N) (hpN : ¬ ringChar Fq ∣ N)
    (G : ℕ → EtSh Λ (AnP K 2))
    (hG : ∀ q, G q = (((A1.cpt K).baseChange (AnP.toSpecK K 2)).Rshriek Λ q).obj
      (famSh Fq K Λ ψ (AnP.toSpecK K 2) (famFn K (AnP.toSpecK K 2) (X ^ N) X (X ^ e) (zc K 0) (zc K 1))
        (unitSh Λ (A1 K)))) :
    IsLisse Λ (G 1) ∧
      (∀ y : AnP K 2, IsClosed ({y} : Set (AnP K 2)) →
        Nonempty (Module.Basis (Fin (N - 1)) Λ (((geomPtAt y).stalkF Λ).obj (G 1)))) ∧
      IsZero (G 0) ∧ ∀ q : ℕ, 3 ≤ q → IsZero (G q) := by
  have hGe : G = fun q => (((A1.cpt K).baseChange (AnP.toSpecK K 2)).Rshriek Λ q).obj
      (famSh Fq K Λ ψ (AnP.toSpecK K 2) (famFn K (AnP.toSpecK K 2) (X ^ N) X (X ^ e) (zc K 0) (zc K 1))
        (unitSh Λ (A1 K))) := funext hG
  subst hGe
  have : Fact l.Prime := ⟨hl⟩
  have : IsNoetherianRing Λ := inferInstance
  exact g2_subgate Fq K Λ ψ (ringExpChar K) l hlK m N e hN he hpN hΛ hψ lam hlam
