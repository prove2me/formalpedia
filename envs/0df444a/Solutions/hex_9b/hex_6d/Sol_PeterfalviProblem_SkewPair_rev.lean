-- Prove2me | solution 1 for PeterfalviProblem.SkewPair.rev
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:38:36.443351+00:00
-- url     : https://prove2.me/submissions/4eaf3356-5838-4721-afeb-559ca0408cfd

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
theorem _root_.solution {A B X Y : GaloisField p q} (h : SkewPair data e A B X Y) :
    SkewPair data e B A (-X) (-Y) := by
  intro w hw hw0
  rw [layer_neg data 1 (show -X * w ^ e = -(X * w ^ e) by ring),
    layer_neg data 1 (show -Y * w ^ e = -(Y * w ^ e) by ring), ← h w hw hw0]
  group
end PeterfalviProblem.SkewPair
