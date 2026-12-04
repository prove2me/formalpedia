-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocOrbCut.isClosed_orbR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:49:47.020186+00:00
-- url     : https://prove2.me/submissions/b2ec9f98-2d4a-4677-84cb-41b3699094c5

import Definitions.hex_a5.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumPf
import Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut
import Theorems.hex_23.hex_93.Thm_Formalism_L2_SG_Pf_LocOrbCut_isClosed_intLow
import Theorems.hex_29.hex_d2.Thm_Formalism_L2_SG_Pf_LocOrbCut_isClosed_intUp
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocOrbCut
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut MeasureTheory
open Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.LocOrbSumPf
open Classical ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
namespace Formalism.L2.SG.Pf.LocOrbCut
theorem _root_.solution [T2Space E] [IsTopologicalRing E] (M : Loc.Model F E) (hRc : IsCompact (M.R : Set E)) {n : ℕ}
    (Z : Matrix (Fin n) (Fin n) E) : IsClosed (orbR M Z) := by
  have hRcl := hRc.isClosed
  have hB : IsCompact (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => (M.R : Set E)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hRc
  have hL : IsCompact {l : Matrix (Fin n) (Fin n) E | Formalism.MainNotions.S.TieN.IntLow M l} :=
    hB.of_isClosed_subset (isClosed_intLow M hRcl) fun l hl =>
      Set.mem_univ_pi.2 fun i => Set.mem_univ_pi.2 fun j => hl.2.2 i j
  have hU : IsCompact {l : Matrix (Fin n) (Fin n) E | Formalism.MainNotions.S.TieN.IntUp M l} :=
    hB.of_isClosed_subset (isClosed_intUp M hRcl) fun l hl =>
      Set.mem_univ_pi.2 fun i => Set.mem_univ_pi.2 fun j => hl.2.2 i j
  have e : orbR M Z = (fun p : Matrix (Fin n) (Fin n) E × Matrix (Fin n) (Fin n) E => p.1 * Z * p.2) ''
      ({l | Formalism.MainNotions.S.TieN.IntLow M l} ×ˢ {ρ | Formalism.MainNotions.S.TieN.IntUp M ρ}) := by
    ext Y
    constructor
    · rintro ⟨l, ρ, hl, hρ, rfl⟩
      exact ⟨(l, ρ), ⟨hl, hρ⟩, rfl⟩
    · rintro ⟨⟨l, ρ⟩, ⟨hl, hρ⟩, rfl⟩
      exact ⟨l, ρ, hl, hρ, rfl⟩
  rw [e]
  exact ((hL.prod hU).image ((continuous_fst.matrix_mul continuous_const).matrix_mul continuous_snd)).isClosed
end Formalism.L2.SG.Pf.LocOrbCut
