-- Prove2me | solution 1 for PeterfalviProblem.ConjPair.chain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:49:40.61592+00:00
-- url     : https://prove2.me/submissions/59ba1992-0587-4957-82da-b1f35148fef7

import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
section
namespace PeterfalviProblem
section PairComposition
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace ConjPair
variable {data : Witness p q G} {e : ℕ}
private theorem layer_split (data : Witness p q G) (i : ℕ)
    {x y z : GaloisField p q} (h : x = y + z) :
    layerFieldHom data i (Multiplicative.ofAdd x)
      = layerFieldHom data i (Multiplicative.ofAdd y) *
        layerFieldHom data i (Multiplicative.ofAdd z) := by
  subst h
  rw [ofAdd_add]
  exact map_mul _ _ _
private theorem layer_neg (data : Witness p q G) (i : ℕ)
    {x y : GaloisField p q} (h : x = -y) :
    layerFieldHom data i (Multiplicative.ofAdd x)
      = (layerFieldHom data i (Multiplicative.ofAdd y))⁻¹ := by
  subst h
  rw [ofAdd_neg]
  exact map_inv _ _
end ConjPair
end PairComposition
end PeterfalviProblem
end

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
namespace ConjPair
theorem _root_.solution (data : Witness p q G) (hp : p = 3)
    {e : ℕ} {s s' s'' : GaloisField p q}
    (h₁ : ConjPair data e s s') (h₂ : ConjPair data e s' s'') :
    ConjPair data e s'' s := by
  subst hp
  have : CharP (GaloisField 3 q) 3 := by
    rw [← Algebra.charP_iff (ZMod 3) (GaloisField 3 q) 3]
    exact ZMod.charP 3
  intro v hv hv0
  have h1 := h₁ v hv hv0
  have h2 := h₂ v hv hv0
  have hdouble : layerFieldHom data 0 (Multiplicative.ofAdd (v + v)) *
      layerFieldHom data 1 (Multiplicative.ofAdd (s * v ^ e)) *
      (layerFieldHom data 0 (Multiplicative.ofAdd (v + v)))⁻¹
      = layerFieldHom data 1 (Multiplicative.ofAdd (s'' * v ^ e)) := by
    rw [ConjPair.layer_split data 0 (rfl : v + v = v + v)]
    calc (layerFieldHom data 0 (Multiplicative.ofAdd v) *
          layerFieldHom data 0 (Multiplicative.ofAdd v)) *
          layerFieldHom data 1 (Multiplicative.ofAdd (s * v ^ e)) *
          (layerFieldHom data 0 (Multiplicative.ofAdd v) *
            layerFieldHom data 0 (Multiplicative.ofAdd v))⁻¹
        = layerFieldHom data 0 (Multiplicative.ofAdd v) *
          (layerFieldHom data 0 (Multiplicative.ofAdd v) *
            layerFieldHom data 1 (Multiplicative.ofAdd (s * v ^ e)) *
            (layerFieldHom data 0 (Multiplicative.ofAdd v))⁻¹) *
          (layerFieldHom data 0 (Multiplicative.ofAdd v))⁻¹ := by group
      _ = layerFieldHom data 0 (Multiplicative.ofAdd v) *
          layerFieldHom data 1 (Multiplicative.ofAdd (s' * v ^ e)) *
          (layerFieldHom data 0 (Multiplicative.ofAdd v))⁻¹ := by rw [h1]
      _ = _ := h2
  have hvv : v + v = -v := by
    have h3 : (3 : GaloisField 3 q) = 0 := by
      exact_mod_cast CharP.cast_eq_zero (GaloisField 3 q) 3
    linear_combination v * h3
  rw [hvv, ConjPair.layer_neg data 0 (rfl : -v = -v), inv_inv] at hdouble
  rw [← hdouble]
  group
end ConjPair
end PeterfalviProblem
