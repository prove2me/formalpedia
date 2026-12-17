-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Alg.cptRep_mem_typePart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:59:45.458331+00:00
-- url     : https://prove2.me/submissions/3de41d36-1b72-46ad-b042-c2b278ce163b

import Definitions.hex_c8.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_GrowPHolds
import Definitions.hex_91.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PrHolds
import Definitions.hex_f5.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_CptRepMemTypePart
import Theorems.hex_3f.hex_4c.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_Leaf2Aux_Alg_coeffSpan_rt
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_3d.hex_e7.Thm_GlobalTheory_LevelTypeProj_finRep_cptRep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory ComplexConjugate
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CapOrth GlobalTheory.LevelTypeProj GlobalTheory.PRep
  GlobalTheory.CuspRep.LocEx PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.PrAdm
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Alg
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Alg
theorem _root_.solution {L : Subgroup (GL (Fin N) (Af E))} {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {ρ : Representation ℂ (Kinf E N) Y} {f : Sm E N} (hf : f ∈ typePart L ρ) (k : Kinf E N) :
    cptRep E N k f ∈ typePart L ρ := by
  refine ⟨fun l hl => by rw [finRep_cptRep, hf.1 l hl], fun g => ?_⟩
  have e : (fun k' : Kinf E N => (cptRep E N k' (cptRep E N k f)).1 g) =
      fun k' => (fun k'' : Kinf E N => (cptRep E N k'' f).1 g) (k' * k) := by
    funext k'
    rw [← Module.End.mul_apply, ← map_mul]
  rw [e]
  exact coeffSpan_rt ρ (hf.2 g) k
end PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Alg
