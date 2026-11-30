-- Prove2me | solution 1 for PeterfalviProblem.ConjPair.neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:48:40.979531+00:00
-- url     : https://prove2.me/submissions/821f6a81-799b-46da-af86-95ac7b88b969

import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
section
namespace PeterfalviProblem
section PairComposition
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
private theorem conj_inv {H : Type*} [Group H] {x b c : H}
    (h : x * b * x⁻¹ = c) : x * b⁻¹ * x⁻¹ = c⁻¹ := by
  rw [← h]; group
namespace ConjPair
variable {data : Witness p q G} {e : ℕ}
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
open PeterfalviProblem.ConjPair
variable {data : Witness p q G} {e : ℕ}
namespace PeterfalviProblem.ConjPair
theorem _root_.solution {s s' : GaloisField p q} (h : ConjPair data e s s') :
    ConjPair data e (-s) (-s') := by
  intro v hv hv0
  rw [layer_neg data 1 (show -s * v ^ e = -(s * v ^ e) by ring),
    layer_neg data 1 (show -s' * v ^ e = -(s' * v ^ e) by ring)]
  exact conj_inv (h v hv hv0)
end PeterfalviProblem.ConjPair
