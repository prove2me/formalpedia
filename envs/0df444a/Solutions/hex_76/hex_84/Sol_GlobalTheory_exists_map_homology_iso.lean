-- Prove2me | solution 1 for GlobalTheory.exists_map_homology_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:59:26.757919+00:00
-- url     : https://prove2.me/submissions/a86346ce-55a0-4ac5-99ee-b5c45ba38538

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open CategoryTheory Limits Semicont
universe v u w
variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
namespace GlobalTheory
theorem _root_.solution {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] (K : HomologicalComplex C c) (i : ι)
    [F.PreservesLeftHomologyOf (K.sc i)] :
    ∃ e : F.obj (K.homology i) ≅ ((F.mapHomologicalComplex c).obj K).homology i,
      F.map (K.homologyπ i) ≫ e.hom =
        ((F.mapHomologicalComplex c).obj K).liftCycles (F.map (K.iCycles i)) (c.next i) rfl
          (map_iCycles_d F K i _) ≫ ((F.mapHomologicalComplex c).obj K).homologyπ i := by
  let h := (ShortComplex.LeftHomologyData.canonical (K.sc i)).map F
  refine ⟨h.homologyIso.symm, h.π_comp_homologyIso_inv.trans ?_⟩
  refine congrArg (· ≫ ((K.sc i).map F).homologyπ) ?_
  exact (cancel_mono ((K.sc i).map F).iCycles).1 (h.cyclesIso_inv_comp_iCycles.trans
    (((F.mapHomologicalComplex c).obj K).liftCycles_i _ _ _ _).symm)
end GlobalTheory
