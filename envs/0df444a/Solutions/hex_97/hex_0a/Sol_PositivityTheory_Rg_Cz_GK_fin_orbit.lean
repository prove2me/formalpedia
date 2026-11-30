-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.GK.fin_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:45:45.102142+00:00
-- url     : https://prove2.me/submissions/71ea8ae5-d3b2-4641-8760-00f201b92774

import Definitions.hex_ed.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CompactUnitaryGroups_IsCompactUnitaryGroup
import Definitions.hex_65.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_UnitaryCurves_ExistsUnitaryCurve
import Definitions.hex_2f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfinitesimalCharacterQuantumDet
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_e0.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_UnitaryCurves_StarMulOfPlaces
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.GK
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace PositivityTheory.Rg.Cz.GK
theorem _root_.solution (π : CuspSub E a) (y : π.V) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun γ => π.op (.cpt γ) y)) := by
  have h := (π.cusp y.1 y.2).1.kfin
  have e : (Submodule.span ℂ (Set.range fun γ => π.op (.cpt γ) y)).map π.V.subtype =
      Submodule.span ℂ (Set.range fun k => cptRep E a k y.1) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  have : FiniteDimensional ℂ ((Submodule.span ℂ (Set.range fun γ => π.op (.cpt γ) y)).map π.V.subtype) := e ▸ h
  exact LinearEquiv.finiteDimensional (Submodule.equivMapOfInjective _ π.V.injective_subtype _).symm
end PositivityTheory.Rg.Cz.GK
