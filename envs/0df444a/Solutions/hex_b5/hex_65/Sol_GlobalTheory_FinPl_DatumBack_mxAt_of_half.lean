-- Prove2me | solution 1 for GlobalTheory.FinPl.DatumBack.mxAt_of_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T18:42:28.457527+00:00
-- url     : https://prove2.me/submissions/8cd6f1fa-106e-4638-bb7c-3b709a4cccdd

import Mathlib
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_47.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceBaseVacuumDatumExistsUnique
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_ba.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDatumCarriedBackToBaseVacuum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_5f.hex_a2.Thm_GlobalTheory_FinPl_LatMem_tmul_mem_idAt
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer lastPair)
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.DatumBack
open GlobalTheory.PlaceModel GlobalTheory.PlaceDatum GlobalTheory.FinPl.OverProof GlobalTheory.FinPl.LatMem
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.FinPl.DatumBack
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (p : SplitPt D k) {u : WO S T} (hu : u ∈ half S T (p.e + cA D p.e)) : MxAt (· = p.v) u := by
  obtain ⟨ε, ⟨β, rfl, -, h0⟩, heq⟩ := p.above
  have hm : algebraMap (AF D.host.F) (AE D) (pairA D.host.F 0 β) ∈ idAt D (· = p.v) := tmul_mem_idAt h0 1
  intro i j
  rw [← (isHalf_iff S T).2 hu i j, heq]
  exact Ideal.mul_mem_right _ _ hm
end GlobalTheory.FinPl.DatumBack
