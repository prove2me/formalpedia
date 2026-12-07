-- Prove2me | solution 1 for GlobalTheory.LieVB.isIso_quotToIm_omega_lie_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:21:55.613055+00:00
-- url     : https://prove2.me/submissions/a65fbfe3-274a-443e-a001-de4d1bc374c3

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_2c.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBidualDualMapEigenImageInclusion
import Definitions.hex_95.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoQuotToImOmegaLieOfSplit
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_31.hex_0e.Thm_GlobalTheory_LieVB_isIso_quotToIm_of_split
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_ProjSpace_resG_appLE
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits MonoidalCategory
  CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.QCoh (IsFiniteQC pullbackSections)
open GlobalTheory.DualPull (adj adj_app pull_ext appLE_resG resG_appLE theta toCut ofCut cutEquiv)
open GlobalTheory.VB GlobalTheory.Conormal
open GlobalTheory GlobalTheory.LieVB
variable {S S' : Scheme.{0}}
variable {O : Type} [CommRing O] {G H : Over S} [GrpObj G] [GrpObj H] [QuasiSeparated G.hom]
  [QuasiSeparated H.hom] (i : OAct O G) (σ : O →+* Γ(S, ⊤))
namespace GlobalTheory.LieVB
theorem _root_.solution {k κ : Type} [Field k] [Algebra k Γ(S, ⊤)] [Fintype κ]
    {τ : κ → (O →+* k)} (hτ : IsSplitBy τ) {g : ℕ} (h : IsVB (omega G) g) (j : κ) :
    IsIso (quotToIm (omegaAct i) (scal S (τ j))) ∧ IsIso (quotToIm (lieAct i) (scal S (τ j))) :=
  have := mono_toBidual_of_isVectorBundle h
  ⟨isIso_quotToIm_of_split _ hτ j, isIso_quotToIm_of_split _ hτ j⟩
end GlobalTheory.LieVB
