-- Prove2me | solution 1 for GlobalTheory.DefiniteMass.stdLat_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:06:02.006289+00:00
-- url     : https://prove2.me/submissions/043de9d0-48ee-480a-a5be-ab913d5fde69

import Mathlib
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_3e.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_MassFormulaPositivity
import Definitions.hex_5d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLocalConjugationSelfDualLatticesHost
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Definitions.hex_88.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormTheoremQuadraticExtension
import Definitions.hex_7f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsCongrIffTraceFormsIsometricCm
import Definitions.hex_fa.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnramifiedOfIsCMUnram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped Matrix
open GlobalTheory GlobalTheory.DefiniteMass
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.LocalConjugacy
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] IsCMField.starRing
namespace GlobalTheory.DefiniteMass
theorem _root_.solution (n : ℕ) : stdLat E n = GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleHarmonicLattice.stdMod E n := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx => ?_
  · rintro _ ⟨j, rfl⟩
    exact GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleHarmonicLattice.single_mem_stdMod j
  · choose a ha using GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleHarmonicLattice.mem_stdMod.1 hx
    rw [pi_eq_sum_univ' x]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [← ha j]
    exact Submodule.smul_mem _ (a j) (Submodule.subset_span ⟨j, rfl⟩)
end GlobalTheory.DefiniteMass
