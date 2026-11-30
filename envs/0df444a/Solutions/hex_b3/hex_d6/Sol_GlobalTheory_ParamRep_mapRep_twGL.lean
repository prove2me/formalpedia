-- Prove2me | solution 1 for GlobalTheory.ParamRep.mapRep_twGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:41:39.562386+00:00
-- url     : https://prove2.me/submissions/87c3cdd2-bbe5-4fd5-981c-ade679e195dc

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_da.hex_20.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleOfTheorem
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_ca.hex_eb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SSAscent
import Definitions.hex_f4.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularDefinite
import Definitions.hex_27.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLatticeComplement
import Definitions.hex_b2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousIotaOQOfData
import Definitions.hex_7c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCharpolyCoeffOfMatrix
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RootsCharpolySmulMatrix
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotMemPlacesOverOfNe
import Theorems.hex_8d.hex_bc.Thm_GlobalTheory_ParamRep_coe_twGL
import Theorems.hex_ba.hex_45.Thm_Formalism_MainNotions_N_mapRep_twGL_coe
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ParamRep
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain GlobalTheory.LocalInv
open GlobalTheory.IndefiniteRowSideFullHecke.NoLocalInvariantsRankParts
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
variable {Γ : Type} [Group Γ]
namespace GlobalTheory.ParamRep
theorem _root_.solution {k l : Type} [CommRing k] [CommRing l] {n : ℕ} (f : k →+* l) (ρ : Γ →* GL (Fin n) k)
    (χ : Γ →* kˣ) :
    mapRep f (Formalism.MainNotions.SumRepresentations.At.twGL ρ χ) =
      Formalism.MainNotions.SumRepresentations.At.twGL (mapRep f ρ) ((Units.map f.toMonoidHom).comp χ) := by
  ext g : 2
  rw [coe_twGL, mapRep_twGL_coe]
  rfl
end GlobalTheory.ParamRep
