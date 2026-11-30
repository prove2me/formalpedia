-- Prove2me | solution 1 for PeterfalviProblem.SkewPair.comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:36:06.832302+00:00
-- url     : https://prove2.me/submissions/4b49c22f-7ee2-4883-9ed6-a1432fd662ab

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
section
namespace PeterfalviProblem
section SkewCalculus
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
private theorem layer_split (data : Witness p q G) (i : ℕ)
    {x y z : GaloisField p q} (h : x = y + z) :
    layerFieldHom data i (Multiplicative.ofAdd x)
      = layerFieldHom data i (Multiplicative.ofAdd y) *
        layerFieldHom data i (Multiplicative.ofAdd z) := by
  subst h
  rw [ofAdd_add]
  exact map_mul _ _ _
namespace SkewPair
variable {data : Witness p q G} {e : ℕ}
end SkewPair
namespace FrobFam
variable {data : Witness p q G} {e : ℕ}
end FrobFam
end SkewCalculus
end PeterfalviProblem
end

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open PeterfalviProblem.SkewPair
variable {data : Witness p q G} {e : ℕ}
namespace PeterfalviProblem.SkewPair
theorem _root_.solution {A B C X₁ Y₁ X₂ Y₂ : GaloisField p q} (h₁ : SkewPair data e A B X₁ Y₁)
    (h₂ : SkewPair data e B C X₂ Y₂) : SkewPair data e A C (X₁ + X₂) (Y₁ + Y₂) := by
  intro w hw hw0
  rw [layer_split data 1 (show (X₁ + X₂) * w ^ e = X₁ * w ^ e + X₂ * w ^ e by ring),
    layer_split data 1 (show (Y₁ + Y₂) * w ^ e = Y₁ * w ^ e + Y₂ * w ^ e by ring),
    ← h₁ w hw hw0, ← h₂ w hw hw0]
  group
end PeterfalviProblem.SkewPair
