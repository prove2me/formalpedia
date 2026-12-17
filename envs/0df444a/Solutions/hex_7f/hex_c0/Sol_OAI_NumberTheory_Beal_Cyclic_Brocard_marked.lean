-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Cyclic.Brocard.marked
-- status  : ACCEPTED   (prove)
-- author  : @Tariolle
-- created : 2026-12-17T08:32:20.000469+00:00
-- url     : https://prove2.me/submissions/e611b4c1-e836-4ada-8572-cf9f41411e8b

import Definitions.hex_a2.hex_5e.Def_OAI_NumberTheory_Beal_Cyclic_Cover
import Definitions.hex_f2.hex_8a.Def_OAI_NumberTheory_Beal_Jets
import Definitions.hex_6a.hex_b5.Def_OAI_NumberTheory_Beal_Cyclic_Global
import Definitions.hex_8f.hex_3f.Def_OAI_NumberTheory_Beal_Cyclic_Local
import Definitions.hex_5e.hex_76.Def_OAI_NumberTheory_Beal_PrimitiveSum
import Definitions.hex_0a.hex_d1.Def_OAI_NumberTheory_Beal_Numerics_Raw
import Definitions.hex_6c.hex_8a.Def_OAI_NumberTheory_Beal_Numerics_Interval
import Definitions.hex_e4.hex_2b.Def_OAI_NumberTheory_Beal_Numerics_Exp
import Definitions.hex_06.hex_a2.Def_OAI_NumberTheory_Beal_Cyclic_Brocard_Defs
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

-- inlined from OAI.NumberTheory.Beal.Cyclic.Score
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Real

theorem score_scale (q σ c d : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    score q σ (t*c) (t*d) = t * score q σ c d := by
  unfold score
  rw [show t*d * (2*(t*c)-t*d) = t^2 * (d * (2*c-d)) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  ring

theorem score_scale_one (q σ d : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    score q σ t (t*d) = t * score q σ 1 d := by
  simpa using score_scale q σ 1 d ht

theorem Local.scaled {s : Shape} {p : Nat.Primes} {q : ℝ} {x : PadicAlgCl p.val} {gain : ℝ}
    (short : Bool) {m : ℝ} (t d j : ℝ)
    (h : JBound (x - ε short) m (m - 1))
    (hm : s.vd p.val < m - s.wild p.val)
    (ht : 0 ≤ t) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hc : t ≤ s.depth p.val short m)
    (hd : t*d ≤ s.depth p.val short m - 1)
    (hj : j ≤ score q (s.weightLog short) 1 d)
    (hg : gain ≤ 2 * s.vf p.val short + t * j) :
    Local s p q x gain := by
  apply Local.active short t (t*d) h hm hc hd (by positivity) (mul_le_of_le_one_right ht hd1)
  rw [score_scale_one _ _ _ ht]
  exact hg.trans (by gcongr)

end OAI.NumberTheory.Beal.Cyclic.Shape

-- inlined from LowJets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace OAI.NumberTheory.Beal.Cyclic.Brocard
open Shape Real

variable {p : Nat.Primes} {x y : PadicAlgCl p.val} {X Y : ℤ} {A J : ℕ}

set_option maxRecDepth 100000 in
lemma rate_ok (s : Bool) : 2 * rate s ≤ score 4 (hex.weightLog s) 1 1 := by
  cases s
  · simp only [rate, score, weightLog, Bool.false_eq_true, ite_false, ite_true]
    exact OAI.NumberTheory.Beal.Numerics.P.le (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.natCast 2) (OAI.NumberTheory.Beal.Numerics.P.sci 155 true 3))
          (OAI.NumberTheory.Beal.Numerics.P.div
            (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.natCast 2)
              (OAI.NumberTheory.Beal.Numerics.P.sub
                (OAI.NumberTheory.Beal.Numerics.P.mul
                  (OAI.NumberTheory.Beal.Numerics.P.mul
                    (OAI.NumberTheory.Beal.Numerics.P.exp
                      (OAI.NumberTheory.Beal.Numerics.P.div
                        (OAI.NumberTheory.Beal.Numerics.P.neg
                          (OAI.NumberTheory.Beal.Numerics.P.div
                            (OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.P.natCast 12) 72 1532495540865888858358347027150309183618739122183602175
                              { l := { n := Int.ofNat 2933659969004688061325, d := 1180591620717411303424 },
                                u := { n := Int.ofNat 2933659969004688061327, d := 1180591620717411303424 } }
                              (Eq.refl true))
                            (OAI.NumberTheory.Beal.Numerics.P.natCast 4) (Eq.refl true)))
                        (OAI.NumberTheory.Beal.Numerics.P.natCast 2) (Eq.refl true))
                      72 5986310706507378352962293074805895248510699696029695 (Eq.refl true))
                    (OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.P.natCast 4)
                      { l := { n := Int.ofNat 2535301200456458802993406410752, d := 1267650600228229401496703205376 },
                        u := { n := Int.ofNat 2535301200456458802993406410752, d := 1267650600228229401496703205376 } }
                      (Eq.refl true)))
                  (OAI.NumberTheory.Beal.Numerics.P.sqrt
                    (OAI.NumberTheory.Beal.Numerics.P.mul OAI.NumberTheory.Beal.Numerics.P.one
                      (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.natCast 2) OAI.NumberTheory.Beal.Numerics.P.one) OAI.NumberTheory.Beal.Numerics.P.one))
                    { l := { n := Int.ofNat 1267650600228229401496703205376, d := 1267650600228229401496703205376 },
                      u := { n := Int.ofNat 1267650600228229401496703205376, d := 1267650600228229401496703205376 } }
                    (Eq.refl true)))
                OAI.NumberTheory.Beal.Numerics.P.one))
            (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.natCast 4) OAI.NumberTheory.Beal.Numerics.P.one) (Eq.refl true))
          (Eq.refl true)
  · simp only [rate, score, weightLog, Bool.false_eq_true, ite_false, ite_true]
    exact OAI.NumberTheory.Beal.Numerics.P.le (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.natCast 2) (OAI.NumberTheory.Beal.Numerics.P.sci 309 true 3))
          (OAI.NumberTheory.Beal.Numerics.P.div
            (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.natCast 2)
              (OAI.NumberTheory.Beal.Numerics.P.sub
                (OAI.NumberTheory.Beal.Numerics.P.mul
                  (OAI.NumberTheory.Beal.Numerics.P.mul
                    (OAI.NumberTheory.Beal.Numerics.P.exp
                      (OAI.NumberTheory.Beal.Numerics.P.div
                        (OAI.NumberTheory.Beal.Numerics.P.neg
                          (OAI.NumberTheory.Beal.Numerics.P.div
                            (OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.natCast 4) (OAI.NumberTheory.Beal.Numerics.P.natCast 3) (Eq.refl true)) 72
                              95780971304118053647396689196894323976171195136475135
                              { l := { n := Int.ofNat 339635044167191787579, d := 1180591620717411303424 },
                                u := { n := Int.ofNat 339635044167191787580, d := 1180591620717411303424 } }
                              (Eq.refl true))
                            (OAI.NumberTheory.Beal.Numerics.P.natCast 4) (Eq.refl true)))
                        (OAI.NumberTheory.Beal.Numerics.P.natCast 2) (Eq.refl true))
                      72 5986310706507378352962293074805895248510699696029695 (Eq.refl true))
                    (OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.P.natCast 4)
                      { l := { n := Int.ofNat 2535301200456458802993406410752, d := 1267650600228229401496703205376 },
                        u := { n := Int.ofNat 2535301200456458802993406410752, d := 1267650600228229401496703205376 } }
                      (Eq.refl true)))
                  (OAI.NumberTheory.Beal.Numerics.P.sqrt
                    (OAI.NumberTheory.Beal.Numerics.P.mul OAI.NumberTheory.Beal.Numerics.P.one
                      (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.natCast 2) OAI.NumberTheory.Beal.Numerics.P.one) OAI.NumberTheory.Beal.Numerics.P.one))
                    { l := { n := Int.ofNat 1267650600228229401496703205376, d := 1267650600228229401496703205376 },
                      u := { n := Int.ofNat 1267650600228229401496703205376, d := 1267650600228229401496703205376 } }
                    (Eq.refl true)))
                OAI.NumberTheory.Beal.Numerics.P.one))
            (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.natCast 4) OAI.NumberTheory.Beal.Numerics.P.one) (Eq.refl true))
          (Eq.refl true)

end OAI.NumberTheory.Beal.Cyclic.Brocard

section
open OAI OAI.NumberTheory OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape OAI.NumberTheory.Beal.Cyclic.Brocard Real
variable {p : Nat.Primes} {x y : PadicAlgCl p.val} {X Y : ℤ} {A J : ℕ}
set_option maxHeartbeats 800000 in
theorem solution (s : Bool) {k : ℕ} (hk : 0 < k) (h3 : p.val = 3 → 5 ≤ k)
    (h : JBound (x - ε s) ((k:ℝ)/2) ((k:ℝ)/2 - 1)) :
    hex.Local p 4 x (gain p s k) := by
  rw [gain, if_neg hk.ne']
  by_cases hp : p.val = 3
  · have hk' : (5:ℝ) ≤ k := by exact_mod_cast h3 hp
    rw [if_neg (show k ≠ 1 by have := h3 hp; omega), if_pos hp]
    refine Local.scaled s ((k:ℝ)/2 - 5/2) 1 (2 * rate s) h ?_
      (by linarith) (by norm_num) le_rfl ?_ ?_ (rate_ok s) ?_
    · norm_num [vd, wild, n, hp]; linarith
    · cases s <;> norm_num [depth, vd, vf, wild, n, hp, (by decide : hex ≠ square)] <;> linarith
    · cases s <;> norm_num [depth, vd, vf, wild, n, hp, (by decide : hex ≠ square)] <;> linarith
    · cases s <;> norm_num [rate, vd, vf, wild, n, hp, (by decide : hex ≠ square)] <;> linarith
  · rw [if_neg hp]
    by_cases h1 : k = 1
    · rw [if_pos h1]
      refine .light s h ?_ ?_
      · norm_num [h1, vd, wild, n, hp]
      · cases s <;> norm_num [h1, depth, vd, vf, wild, n, hp]
    rw [if_neg h1]
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    refine Local.scaled s ((k:ℝ)/2 - 1) 1 (2 * rate s) h ?_
      (by linarith) (by norm_num) le_rfl ?_ ?_ (rate_ok s) ?_
    · norm_num [vd, wild, n, hp]; linarith
    · cases s <;> norm_num [depth, vd, vf, wild, n, hp]
    · cases s <;> norm_num [depth, vd, vf, wild, n, hp]
    · cases s <;> norm_num [rate, vd, vf, wild, n, hp] <;> linarith

end
