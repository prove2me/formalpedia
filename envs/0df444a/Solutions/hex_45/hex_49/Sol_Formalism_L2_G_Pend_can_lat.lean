-- Prove2me | solution 1 for Formalism.L2.G.Pend.can_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T11:35:31.245158+00:00
-- url     : https://prove2.me/submissions/ce009afa-aa21-4d9b-83ea-6a55f7e255d1

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_0b.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HkLatTupUpdate
import Definitions.hex_50.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WeightUpdateAtPlace
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_bc.hex_9a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
section Lev
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {P : Places p O Kf} (C : Level P)
private theorem isLatTup_smul_of_isLatTup (γ : C.Γ) {L : P.Tup} (hL : P.IsLatTup L) : P.IsLatTup (C.smul γ L) := by
  intro v
  obtain ⟨g, hg, hLv⟩ := hL v
  refine ⟨((C.act v γ : GL (Fin (P.m + 1)) (P.Qq v)) : Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) (P.Qq v)) * g, ?_, ?_⟩
  · rw [Matrix.det_mul]
    exact (Matrix.isUnits_det_units _).mul hg
  · show (L v).map _ = _
    rw [hLv]
    unfold colSpan
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1
end Lev
section Levels
variable {p : ℕ} {G : GAtP p} {Fl : Fills G} (Lv : Levels Fl)
end Levels
section Unif
variable {p : ℕ} (G : GAtP p)
end Unif
section OverSys
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
end OverSys
end Formalism.L2.G.Pend
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {P : Places p O Kf} (C : Level P)
namespace Formalism.L2.G.Pend
theorem _root_.solution {L : P.Tup} (hL : P.IsLatTup L) : P.IsLatTup (can C L) := by
  obtain ⟨γ, hγ⟩ := can_rel C L
  have hc : C.smul γ⁻¹ L = can C L := by
    conv_lhs => rw [hγ]
    exact lsmul_inv_lsmul C γ (can C L)
  rw [← hc]
  exact isLatTup_smul_of_isLatTup C γ⁻¹ hL
end Formalism.L2.G.Pend
