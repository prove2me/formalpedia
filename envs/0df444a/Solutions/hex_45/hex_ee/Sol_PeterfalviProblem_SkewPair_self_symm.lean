-- Prove2me | solution 1 for PeterfalviProblem.SkewPair.self_symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:38:38.259527+00:00
-- url     : https://prove2.me/submissions/c735a58d-a69a-4993-99f0-feb4eb087e3b

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
section
namespace PeterfalviProblem
section SkewCalculus
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
private theorem layer_neg (data : Witness p q G) (i : ℕ)
    {x y : GaloisField p q} (h : x = -y) :
    layerFieldHom data i (Multiplicative.ofAdd x)
      = (layerFieldHom data i (Multiplicative.ofAdd y))⁻¹ := by
  subst h
  rw [ofAdd_neg]
  exact map_inv _ _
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
theorem _root_.solution {A X Y : GaloisField p q} (h : SkewPair data e A A X Y) :
    SkewPair data e (-A) (-A) Y X := by
  intro w hw hw0
  rw [layer_neg data 0 (show -A * w = -(A * w) by ring), ← h w hw hw0]
  group
end PeterfalviProblem.SkewPair
