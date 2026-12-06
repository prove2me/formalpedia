-- Prove2me | solution 1 for P2M_GlobalTheory_LieVB_isIso_eigen__eigenIm__of_split_0ada02b56f54
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:41:50.673487+00:00
-- url     : https://prove2.me/submissions/023813e0-3dcd-415c-8926-4cf2eb03b473

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEquivariantToBidual
import Definitions.hex_2c.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBidualDualMapEigenImageInclusion
import Theorems.hex_31.hex_0e.Thm_GlobalTheory_LieVB_isIso_quotToIm_of_split
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_17.hex_a9.Thm_P2M_GlobalTheory_VB_IsSplitBy_isIso_eigen__eigen__bcaf48cd6269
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.QCoh (IsFiniteQC structureModule)
open GlobalTheory.VB
open GlobalTheory GlobalTheory.LieVB
variable {X Y : Scheme.{0}} {F G H : X.Modules} {O : Type} [CommRing O]
variable (ρ : O →+* End F) (σ : O →+* Γ(X, ⊤))
variable {ρ σ}
variable {ρ' : O →+* End G} (σ)
variable (ρ)
namespace GlobalTheory.LieVB
theorem _root_.solution {k κ : Type} [Field k] [Algebra k Γ(X, ⊤)] [Fintype κ]
    {τ : κ → (O →+* k)} (hτ : IsSplitBy τ) [Mono (cartierDualToBidual F)] (j : κ) :
    IsIso (eigenι ρ (scal X (τ j)) ≫ eigenImπ ρ (scal X (τ j))) := by
  classical
  have := hτ.isIso_eigenι_eigenπ ρ j
  have := isIso_quotToIm_of_split ρ hτ j
  rw [← eigenπ_quotToIm, ← Category.assoc]
  infer_instance
end GlobalTheory.LieVB
