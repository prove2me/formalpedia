-- Prove2me | solution 1 for Scott1980.Neighborhood.dsharpU_trianglelefteq_U
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T00:46:07.919643+00:00
-- url     : https://prove2.me/submissions/55b37a0e-67eb-4600-b611-a3c8baadd590

import Definitions.hex_37.hex_2c.Def_Scott1980_Neighborhood_Exercise717Part2
import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod
import Theorems.hex_f0.hex_93.Thm_Scott1980_Neighborhood_U_isUniversal
import Theorems.hex_dc.hex_29.Thm_Scott1980_Neighborhood_Proposition77_dsharp_isEffectivelyGiven

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Example61 Proposition77 Exercise717 Exercise510
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
variable {hD : ∀ X, D.mem X → X.Nonempty}
variable {u : ApproximableMap D E} {v : ApproximableMap (prod E E) E}

theorem solution : Dsharp U U_mem_nonempty ⊴ U := by
  obtain ⟨P⟩ := Proposition77.dsharp_isEffectivelyGiven UComputablePresentation U_mem_nonempty
  have : Countable {S // (Dsharp U U_mem_nonempty).mem S} :=
    Function.Surjective.countable (f := fun n => (⟨P.X n, P.mem_X n⟩ : {S // (Dsharp U U_mem_nonempty).mem S}))
      fun ⟨S, hS⟩ =>
        let ⟨n, hn⟩ := P.surj hS
        ⟨n, Subtype.ext hn⟩
  exact U_isUniversal (Dsharp U U_mem_nonempty)
