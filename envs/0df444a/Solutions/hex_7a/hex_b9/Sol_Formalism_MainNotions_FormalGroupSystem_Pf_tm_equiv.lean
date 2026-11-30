-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.tm_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:12:49.299225+00:00
-- url     : https://prove2.me/submissions/4f893260-e491-4c0a-807c-ab08cf1a46ba

import Definitions.hex_fa.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_KernelSumOfClassData
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_cd.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulUpdate
import Theorems.hex_05.hex_48.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_tm_eq
import Theorems.hex_97.hex_2c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_smul_update
import Theorems.hex_e2.hex_2f.Thm_Formalism_MainNotions_G_LatticeSystems_nt_edge_map
import Theorems.hex_f9.hex_2b.Thm_Formalism_MainNotions_G_LatticeSystems_nt_map_inv
import Theorems.hex_b0.hex_a3.Thm_P2M_Formalism_MainNotions_G_LatticeSystems_nt_map_inv__589a6d1dcd10


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset Formalism.MainNotions.G.LatticeSystems
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (C : Level P) (v : Fin P.nV) (i : ℕ) (F : P.Tup → P.Xsp)
    (hF' : ∀ (γ : C.Γ) (L : P.Tup), F (C.smul γ L) = (C.χ γ : O) • C.actX γ (F L)) (γ : C.Γ) (L : P.Tup) :
    P.Tminus v i F (C.smul γ L) = (C.χ γ : O) • C.actX γ (P.Tminus v i F L) := by
  rw [tm_eq, tm_eq, map_sum, Finset.smul_sum]
  symm
  apply Finset.sum_nbij' (fun A => A.map (nt_phi (P.W v) (C.act v γ)))
    (fun A => A.map (nt_phi (P.W v) (C.act v γ)⁻¹))
  · intro A hA
    have hA' : IsEdge p (P.n' v) i ⟨A, L v⟩ := (tm_fin P v i (L v)).mem_toFinset.mp hA
    exact (tm_fin P v i (C.smul γ L v)).mem_toFinset.mpr (nt_edge_map p (P.n' v) i (C.act v γ) A (L v) hA')
  · intro B hB
    have hB' : IsEdge p (P.n' v) i ⟨B, (L v).map (nt_phi (P.W v) (C.act v γ))⟩ :=
      (tm_fin P v i (C.smul γ L v)).mem_toFinset.mp hB
    have h2 := nt_edge_map p (P.n' v) i (C.act v γ)⁻¹ B ((L v).map (nt_phi (P.W v) (C.act v γ))) hB'
    rw [nt_map_inv] at h2
    exact (tm_fin P v i (L v)).mem_toFinset.mpr h2
  · intro A _
    exact nt_map_inv _ _
  · intro B _
    exact nt_map_inv' _ _
  · intro A _
    have h := hF' γ (Function.update L v A)
    rw [smul_update] at h
    exact h.symm
end Formalism.MainNotions.FormalGroupSystem.Pf
