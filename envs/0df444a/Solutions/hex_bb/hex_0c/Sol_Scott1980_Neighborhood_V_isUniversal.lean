-- Prove2me | solution 1 for Scott1980.Neighborhood.V_isUniversal
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T23:39:14.736913+00:00
-- url     : https://prove2.me/submissions/e8cd0a6d-1421-4412-a6d6-126fbdbc4c98

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Theorems.hex_f0.hex_93.Thm_Scott1980_Neighborhood_U_isUniversal
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Subsystem
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}

theorem solution : IsUniversal.{u} V := by
  intro α D hCount
  obtain ⟨D', hD'_sub, ⟨e⟩⟩ := U_isUniversal.{u} D
  let eUV : DomainIso U V := Exercise718.EffectiveIso.toDomainIso effectiveIso812_UV
  let p : ProjPair D V :=
    (ProjPair.ofIso e).comp ((ProjPair.ofSubsystem hD'_sub).comp (ProjPair.ofIso eUV))
  exact ⟨Dprime p.inj p.proj, Dprime_subsystem p.inj p.proj,
    ⟨dprimeEquiv p.inj p.proj p.proj_comp_inj p.inj_comp_proj_le⟩⟩
