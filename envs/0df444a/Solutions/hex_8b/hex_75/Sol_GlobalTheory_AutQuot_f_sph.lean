-- Prove2me | solution 1 for GlobalTheory.AutQuot.f_sph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:45:31.329007+00:00
-- url     : https://prove2.me/submissions/1d2eaf5d-d132-417e-a574-d7e35234d6c9

import Mathlib
import Definitions.hex_da.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InfOfNodupAlg
import Definitions.hex_63.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceLocalComponentExistsUniqueClassStatement
import Definitions.hex_22.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SatakeParametersInertPlaceIndependentOfModelStatement
import Definitions.hex_77.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgWeightHighestWeightExistsUniqueAntitoneStatement
import Definitions.hex_b3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgWeightContragredientExistsUniqueStatement
import Definitions.hex_93.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoordinateModelOfAlgWeightStatement
import Definitions.hex_3b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AutomorphicRepCmQuotientModelStatement
import Definitions.hex_8b.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AutomorphicMultiplicityEqOfIsoStatement
import Definitions.hex_51.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalComponentConjSplitPlaceStatement
import Definitions.hex_04.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalReciprocityUnramifiedSphericalStatement
import Definitions.hex_fb.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SphericalVectorFixedLocalStatement
import Definitions.hex_43.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAutomorphicSideEmptyLocal
import Theorems.hex_46.hex_c8.Thm_GlobalTheory_AutQuot_autIso_symm
import Theorems.hex_d1.hex_35.Thm_GlobalTheory_AutQuot_rep_iso
import Theorems.hex_11.hex_0d.Thm_GlobalTheory_AutQuot_sphAt_iso
import Theorems.hex_07.hex_86.Thm_GlobalTheory_AutQuot_overPl_unique
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting
  NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.AutQuot
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (T : GlobalTheory.RowTie.WDTie D.nd D.naut)
namespace GlobalTheory.AutQuot
theorem _root_.solution (π : NG.AutRep D.host.E D.R.nV) (w : PlE D.host) (v : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)))
    (hv : NG.OverPl w v) : (∃ v', NG.OverPl w v' ∧ (clsA π).rep.SphAt v') ↔ π.SphAt v := by
  constructor
  · rintro ⟨v', hv', hs⟩
    rw [overPl_unique hv hv']
    exact sphAt_iso (rep_iso π) hs
  · intro hs
    exact ⟨v, hv, sphAt_iso (autIso_symm (rep_iso π)) hs⟩
end GlobalTheory.AutQuot
