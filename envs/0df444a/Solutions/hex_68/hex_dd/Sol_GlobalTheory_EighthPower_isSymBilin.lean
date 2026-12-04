-- Prove2me | solution 1 for GlobalTheory.EighthPower.isSymBilin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:55:43.617622+00:00
-- url     : https://prove2.me/submissions/6b2effbc-275e-497c-bdbe-03fc9869bd36

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_fa.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfUnimodular
import Definitions.hex_28.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxes
import Definitions.hex_d3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleFormBundlePowerOfPosDef
import Definitions.hex_29.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenOfIsLocallyNoetherian
import Definitions.hex_3a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SmoothIsMultiplicative
import Definitions.hex_14.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsSharpAndPrim
import Theorems.hex_51.hex_44.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_diag
import Theorems.hex_3b.hex_99.Thm_GlobalTheory_Biadditive_biadditive_of_triv_axes
import Theorems.hex_5c.hex_1a.Thm_GlobalTheory_MatrixBundle_isSymBilin_of_gen
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.EighthPower
open MatrixBundle CechPic
variable {h g : ℕ} {W : Matrix (Fin 8) (Fin 8) ℤ} {J : Type} {k : ℕ} {o : Type} [CommRing o] {b : TBase o k}
  {S : Scheme.{0}} {s : S ⟶ Sp o}
namespace GlobalTheory.EighthPower
theorem _root_.solution (hG : Out.GlobalFnsSt) {ζ : o} (c : SiegPre h k ζ s) (hc : Out.RelAmple c.A c.diag) :
    IsSymBilin (cls c.P c.isLB) :=
  isSymBilin_of_gen c.isLB (fun T x x' y => (Biadditive.biadditive_of_triv_axes hG S c.A c.diag c.ab
    (pull_isLB c.isLB _) hc c.P c.isLB c.rig₁ c.rig₂ T x x' y).1) c.symm
end GlobalTheory.EighthPower
