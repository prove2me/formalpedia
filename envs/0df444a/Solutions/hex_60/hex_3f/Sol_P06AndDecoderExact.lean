-- Prove2me | solution 1 for P06AndDecoderExact
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-12T05:22:05.798189+00:00
-- url     : https://prove2.me/submissions/137b0044-039e-4f3d-be9c-1bf8751a620b

import Definitions.hex_23.hex_60.Def_P06AndDecoder

namespace P06AndDecoder
variable {R : Type} (o : F2Ops R)

theorem muRight (x : R) : o.m x o.u = x := by rw [o.mc,o.mu]
theorem distRight (x y z : R) : o.m (o.a x y) z = o.a (o.m x z) (o.m y z) := by
  rw [o.mc _ z,o.dist,o.mc z x,o.mc z y]

theorem decode (y v t : R) : standardDecode o y v t = o.m v t := by
  unfold standardDecode d₁ d₂ d₃ onePlus
  rw [o.ma (o.a o.u y),← o.ma v y, o.mc v y,o.ma y v,
      o.dist v o.u t,muRight,o.dist y o.u v,muRight,o.dist y,
      ← o.aa y y,o.self,o.az,← o.aa (o.m y v),o.self,o.az,
      distRight,o.mu,o.ac (o.m v t),← o.aa,o.self,o.az]

def value (a b c d e f v t : Bool) :=
  bxor a (bxor b (bxor (c && v) (bxor (d && t) (bxor (e && !v) (f && !t)))))

theorem corner (a : Fin 10 → Bool) (v t : Bool) :
    affineDecode a true v t = value (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) v t := by
  cases v <;> cases t <;> simp [affineDecode,value,source,d₁,d₂,d₃,onePlus,boolSlot,boolOps,bxor]

theorem four (a b c d e f : Bool) :
    ¬(value a b c d e f false false = false ∧ value a b c d e f false true = false ∧
      value a b c d e f true false = false ∧ value a b c d e f true true = true) := by
  decide +revert +kernel

theorem noAffineDecoder (a : Fin 10 → Bool) :
    ¬ ∀ y v t : Bool, affineDecode a y v t = (v && t) := by
  intro h
  have eq (v t : Bool) := (corner a v t).symm.trans (h true v t)
  exact four _ _ _ _ _ _ ⟨eq false false,eq false true,eq true false,eq true true⟩

end P06AndDecoder

theorem solution : (∀ (R : Type) (o : P06AndDecoder.F2Ops R) (y v t : R),
      P06AndDecoder.standardDecode o y v t = o.m v t ∧ P06AndDecoder.guardedDecode o y v t = o.m v t) ∧
    (∀ a : Fin 10 → Bool, ¬ ∀ y v t : Bool, P06AndDecoder.affineDecode a y v t = (v && t)) ∧
    (∀ c : Bool, ¬ ∀ v t : Bool, c = (v && t)) ∧
    (∀ y v t : Bool, P06AndDecoder.standardModels y v t = P06AndDecoder.guardedModels y v t) := by
  refine ⟨fun R o y v t => ⟨P06AndDecoder.decode o y v t,P06AndDecoder.decode o y v t⟩,
    P06AndDecoder.noAffineDecoder,?_,?_⟩
  · decide +kernel
  · decide +kernel
