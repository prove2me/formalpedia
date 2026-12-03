-- Prove2me | solution 1 for GlobalTheory.EighthPower.exists_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:01:31.450346+00:00
-- url     : https://prove2.me/submissions/29c7c8af-756d-4c05-909b-e2d6d63f7658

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
import Theorems.hex_97.hex_9d.Thm_GlobalTheory_PowGrp_powers
import Theorems.hex_b5.hex_b9.Thm_GlobalTheory_PowGrp_relDim_powObj
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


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
namespace GlobalTheory.EighthPower
theorem _root_.solution {S : Scheme.{0}} (A : Over S) [GrpObj A] (hA : IsAbelianScheme A) {h : ℕ}
    (hd : SmoothOfRelativeDimension h A.hom) (n : ℕ) : ∃ (G : Over S) (_ : GrpObj G) (pr : Fin n → (G ⟶ A)),
      IsAbelianScheme G ∧ SmoothOfRelativeDimension (n * h) G.hom ∧ (∀ u, IsMonHom (pr u)) ∧
      ∀ (T : Over S) (y : Fin n → (T ⟶ A)), ∃! x : T ⟶ G, ∀ u, x ≫ pr u = y u :=
  ⟨Out.powObj A n, inferInstance, Out.powPr A, (PowGrp.powers S _ A n (Out.powIsPowGrp A n)).2.2.2.1 hA,
    PowGrp.relDim_powObj A h hd n, fun u => Out.powPr.isMonHom A u, fun T y =>
    ⟨(Out.powIsLimit A n).lift (Fan.mk T y), fun u => (Out.powIsLimit A n).fac (Fan.mk T y) ⟨u⟩,
      fun x hx => (Out.powIsLimit A n).uniq (Fan.mk T y) x fun u => hx u.as⟩⟩
end GlobalTheory.EighthPower
