-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Cyclic.Brocard.height_of_global
-- status  : ACCEPTED   (prove)
-- author  : @Tariolle
-- created : 2026-12-17T08:32:26.245968+00:00
-- url     : https://prove2.me/submissions/54b6fd61-6e55-40b4-8cd7-8d3641eaf71f

import Definitions.hex_a2.hex_5e.Def_OAI_NumberTheory_Beal_Cyclic_Cover
import Definitions.hex_f2.hex_8a.Def_OAI_NumberTheory_Beal_Jets
import Definitions.hex_6a.hex_b5.Def_OAI_NumberTheory_Beal_Cyclic_Global
import Definitions.hex_8f.hex_3f.Def_OAI_NumberTheory_Beal_Cyclic_Local
import Definitions.hex_5e.hex_76.Def_OAI_NumberTheory_Beal_PrimitiveSum
import Definitions.hex_0a.hex_d1.Def_OAI_NumberTheory_Beal_Numerics_Raw
import Definitions.hex_6c.hex_8a.Def_OAI_NumberTheory_Beal_Numerics_Interval
import Definitions.hex_e4.hex_2b.Def_OAI_NumberTheory_Beal_Numerics_Exp
import Definitions.hex_06.hex_a2.Def_OAI_NumberTheory_Beal_Cyclic_Brocard_Defs
import Theorems.hex_c3.hex_e7.Thm_OAI_NumberTheory_Beal_Cyclic_Brocard_oriented_local
import Theorems.hex_d5.hex_ed.Thm_OAI_NumberTheory_Beal_Cyclic_DegreeSix_arch
import Theorems.hex_9b.hex_d7.Thm_OAI_NumberTheory_Beal_Cyclic_DegreeSix_envelope
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

-- inlined from OAI.NumberTheory.Beal.Cyclic.Shape
/-!
Basic identities for square and hexagon roots.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Shape

variable (s : Shape) {K L : Type*} [Field K] [Field L]

lemma exists_root (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ w : K, s.Root w := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq ((s.e:K)^2 - 4) (show 0 < 2 by decide)
  exact ⟨(d - s.e)/2, by unfold Root; linear_combination hd / 4⟩

namespace Root

variable {s} {w z : K}

open scoped ComplexConjugate

end Root
end OAI.NumberTheory.Beal.Cyclic.Shape

-- inlined from OAI.NumberTheory.Beal.Cyclic.PrimeSum
/-! Convenience lemmas for prime sums and valuations. -/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real Function

structure HasPrimeSum (f : Nat.Primes → ℝ) (x : ℝ) : Prop where
  fin : f.HasFiniteSupport
  eq : primeSum f = x

namespace HasPrimeSum

variable {f g : Nat.Primes → ℝ} {x y : ℝ}

lemma zero : HasPrimeSum (fun _ => 0) 0 :=
  ⟨hasFiniteSupport_zero, by simp [primeSum]⟩

lemma factorization (n : ℕ) :
    HasPrimeSum (fun p => (n.factorization p.val : ℝ)) (log n) := by
  constructor
  · exact (n.factorization.hasFiniteSupport.comp (g := fun a : ℕ => (a : ℝ)) (by simp))
      |>.comp_of_injective (g := fun p : Nat.Primes => p.val) Subtype.val_injective
  · rw [log_nat_eq_sum_factorization]
    refine (finsum_subtype_eq_finsum_cond (f := fun p => (n.factorization p : ℝ) * log p)
      Nat.Prime).trans (finsum_cond_eq_sum_of_cond_iff _ ?_)
    intro p hp
    have ne : n.factorization p ≠ 0 := by intro h; simp [h] at hp
    exact iff_of_true (by by_contra h; exact ne (Nat.factorization_eq_zero_of_not_prime n h))
      (Finsupp.mem_support_iff.mpr ne)

end HasPrimeSum

variable {p : ℕ} [hp : Fact p.Prime] {x : PadicAlgCl p} {c d : ℝ}

end OAI.NumberTheory.Beal.Cyclic

-- inlined from OAI.NumberTheory.Beal.Cyclic.DegreeSix
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real

inductive ShortWeight : ℕ → ℝ → Prop where
  | four : ShortWeight 4 0.22362
  | five : ShortWeight 5 0.25609
  | seven : ShortWeight 7 0.28297
  | eleven : ShortWeight 11 0.29906

inductive LongWeight : ℕ → ℝ → Prop where
  | four : LongWeight 4 0.08986
  | five : LongWeight 5 0.11453
  | seven : LongWeight 7 0.13496
  | eleven : LongWeight 11 0.14718

structure DegreeSix : Prop where
  bound {A J C a b : ℕ} {i j : ℝ} :
    PrimitiveSum A J C → ShortWeight a i → LongWeight b j →
    Full a A → Full b J → Full 3 C →
    i * log A + j * log J ≤ max (logHt A J C / 3) 10 + 2.333

end OAI.NumberTheory.Beal.Cyclic

-- inlined from OAI.NumberTheory.Beal.Cyclic.DegreeSixBound
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Shape Real

namespace DegreeSix

variable {A J C a b : ℕ} {i j : ℝ} {p : Nat.Primes}

/-! ## Constants -/

/-! ## Active primes -/

variable {s : Bool} {m M : ℝ}

/-! ## Inactive primes -/

/-! ## Local calculations -/

variable {x y : PadicAlgCl p.val} {X Y : ℤ}

/-! ## Archimedean estimate -/

/-! ## Envelope -/

lemma signed (h : PrimitiveSum A J C) :
    ∃ X Y : ℤ, X.natAbs = A ∧ Y.natAbs = J ∧ Y-X = C := by
  rcases h.eqn with h | h | h
  · exact ⟨-A, -J, by omega⟩
  · exact ⟨A, J, by omega⟩
  · exact ⟨-A, J, by omega⟩

lemma overhead :
    log 2 + hex.delta + max 0 (log 3 + budget 4) + log 3 / 2 ≤ 2.333 := by
  simp only [delta, e, budget]
  exact OAI.NumberTheory.Beal.Numerics.P.le
        (OAI.NumberTheory.Beal.Numerics.P.add
          (OAI.NumberTheory.Beal.Numerics.P.add
            (OAI.NumberTheory.Beal.Numerics.P.add
              (OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (nat_lit 72)
                (nat_lit 95780971304118053647396689196894323976171195136475135)
                { l := { n := Int.ofNat (nat_lit 818323753292969962226), d := nat_lit 1180591620717411303424 },
                  u := { n := Int.ofNat (nat_lit 818323753292969962227), d := nat_lit 1180591620717411303424 } }
                (Eq.refl true))
              (OAI.NumberTheory.Beal.Numerics.P.log
                (OAI.NumberTheory.Beal.Numerics.P.sqrt
                  (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4))
                    (OAI.NumberTheory.Beal.Numerics.P.pow (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 1)) (nat_lit 2)))
                  {
                    l :=
                      { n := Int.ofNat (nat_lit 2195635245840476761639769790215),
                        d := nat_lit 1267650600228229401496703205376 },
                    u :=
                      { n := Int.ofNat (nat_lit 2195635245840476761639769790216),
                        d := nat_lit 1267650600228229401496703205376 } }
                  (Eq.refl true))
                (nat_lit 72) (nat_lit 23945242826029513411849172299223580994042798784118783)
                { l := { n := Int.ofNat (nat_lit 648506231209374068436), d := nat_lit 1180591620717411303424 },
                  u := { n := Int.ofNat (nat_lit 648506231209374068437), d := nat_lit 1180591620717411303424 } }
                (Eq.refl true)))
            (OAI.NumberTheory.Beal.Numerics.P.max OAI.NumberTheory.Beal.Numerics.P.zero
              (OAI.NumberTheory.Beal.Numerics.P.add
                (OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 3)) (nat_lit 72)
                  (nat_lit 95780971304118053647396689196894323976171195136475135)
                  { l := { n := Int.ofNat (nat_lit 1297012462418748136872), d := nat_lit 1180591620717411303424 },
                    u := { n := Int.ofNat (nat_lit 1297012462418748136874), d := nat_lit 1180591620717411303424 } }
                  (Eq.refl true))
                (OAI.NumberTheory.Beal.Numerics.P.sub
                  (OAI.NumberTheory.Beal.Numerics.P.add
                    (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2))
                      (OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) (nat_lit 72)
                        (nat_lit 383123885216472214589586756787577295904684780545900543)
                        { l := { n := Int.ofNat (nat_lit 1636647506585939924452), d := nat_lit 1180591620717411303424 },
                          u := { n := Int.ofNat (nat_lit 1636647506585939924454), d := nat_lit 1180591620717411303424 } }
                        (Eq.refl true)))
                    (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2))
                      (OAI.NumberTheory.Beal.Numerics.P.sub
                        (OAI.NumberTheory.Beal.Numerics.P.mul
                          (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4))
                            (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) OAI.NumberTheory.Beal.Numerics.P.one) (Eq.refl true))
                          (OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) (nat_lit 72)
                            (nat_lit 383123885216472214589586756787577295904684780545900543)
                            { l := { n := Int.ofNat (nat_lit 1636647506585939924452), d := nat_lit 1180591620717411303424 },
                              u :=
                                { n := Int.ofNat (nat_lit 1636647506585939924454), d := nat_lit 1180591620717411303424 } }
                            (Eq.refl true)))
                        (OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) OAI.NumberTheory.Beal.Numerics.P.one) (nat_lit 72)
                          (nat_lit 95780971304118053647396689196894323976171195136475135)
                          { l := { n := Int.ofNat (nat_lit 1297012462418748136872), d := nat_lit 1180591620717411303424 },
                            u := { n := Int.ofNat (nat_lit 1297012462418748136874), d := nat_lit 1180591620717411303424 } }
                          (Eq.refl true)))))
                  (OAI.NumberTheory.Beal.Numerics.P.sci (nat_lit 483) true (nat_lit 2))))))
          (OAI.NumberTheory.Beal.Numerics.P.div
            (OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 3)) (nat_lit 72)
              (nat_lit 95780971304118053647396689196894323976171195136475135)
              { l := { n := Int.ofNat (nat_lit 1297012462418748136872), d := nat_lit 1180591620717411303424 },
                u := { n := Int.ofNat (nat_lit 1297012462418748136874), d := nat_lit 1180591620717411303424 } }
              (Eq.refl true))
            (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (Eq.refl true)))
        (OAI.NumberTheory.Beal.Numerics.P.sci (nat_lit 2333) true (nat_lit 3)) (Eq.refl true)

end DegreeSix

open DegreeSix

end OAI.NumberTheory.Beal.Cyclic

-- inlined from HeightBridge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace OAI.NumberTheory.Beal.Cyclic.Brocard
open Shape DegreeSix Real

variable {p : Nat.Primes} {x y : PadicAlgCl p.val} {X Y : ℤ} {A J : ℕ}

lemma finite_contribution (A J : ℕ) : (contribution A J).HasFiniteSupport := by
  refine ((HasPrimeSum.factorization A).fin.union (HasPrimeSum.factorization J).fin).subset ?_
  intro p h
  by_contra he
  simp [Function.mem_support] at he
  exact h (by simp [contribution, gain, he.1, he.2])

end OAI.NumberTheory.Beal.Cyclic.Brocard

section
open OAI OAI.NumberTheory OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape OAI.NumberTheory.Beal.Cyclic.DegreeSix OAI.NumberTheory.Beal.Cyclic.Brocard Real
variable {p : Nat.Primes} {x y : PadicAlgCl p.val} {X Y : ℤ} {A J : ℕ}
set_option maxHeartbeats 800000 in
theorem solution (hg : Global Shape.Local)
    (h : PrimitiveSum A J 1) (h2 : 1 ≤ A.factorization 2 + J.factorization 2)
    (h3 : 5 ≤ A.factorization 3 + J.factorization 3) :
    primeSum (contribution A J) ≤ max (logHt A J 1 / 3) 10 + 2.333 := by
  obtain ⟨X, Y, hX, hY, hd⟩ := signed h
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 2 by decide)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (show 0 < 2 by decide)
  obtain ⟨ω, hω⟩ := hex.exists_root Qbar
  obtain ⟨R, card, mem, stable, avoid⟩ :=
    envelope ω hx hy (by have := h.a_pos; omega) (by have := h.b_pos; omega)
      (by have := h.c_pos; omega)
  let L := max (logHt A J 1 / 3) 10
  have hb : primeSum (contribution A J) ≤
      log 2 + L + hex.delta + max 0 (log ((hex.n : ℝ)*R.card/2) + budget 4) := by
    apply hg hex ω R (fun _ : Unit ↦ y+x) (fun _ ↦ y-x) 4 _ (contribution A J)
      (fun _ ↦ 0) hω stable avoid (fun _ ↦ mem) (by norm_num)
      (finite_contribution A J) HasPrimeSum.zero.fin
    · intro _ σ
      rw [map_add, map_sub]
      exact (arch h hX hY hd (by rw [← map_pow, hx, map_intCast])
        (by rw [← map_pow, hy, map_intCast])).trans (add_le_add le_rfl (le_max_left ..))
    · intro q σ
      simp only [map_add, map_sub]
      obtain ⟨loc, pad⟩ := oriented_local (p:=q) (x:=σ x) (y:=σ y) h h2 h3 hX hY hd
        (by rw [← map_pow, hx, map_intCast]) (by rw [← map_pow, hy, map_intCast])
      exact ⟨fun _ ↦ contribution A J q, fun _ ↦ ⟨loc, pad.le⟩, by simp [pad]⟩
    · have hL : 10 ≤ L := le_max_right ..
      rw [HasPrimeSum.zero.eq]
      linarith [log_pos (show (1:ℝ) < 2 by norm_num)]
  rw [card, show (hex.n : ℝ)*((2:ℕ):ℝ)/2 = 3 by norm_num [n]] at hb
  change _ ≤ L + _
  linarith [overhead, log_pos (show (1:ℝ) < 3 by norm_num)]

end
