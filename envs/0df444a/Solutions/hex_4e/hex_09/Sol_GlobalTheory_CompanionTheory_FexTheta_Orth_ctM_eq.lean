-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexTheta.Orth.ctM_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:49:55.838086+00:00
-- url     : https://prove2.me/submissions/03a64cef-aa25-477b-ab43-ca6817983d48

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_fa.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterTrivialOfNonzeroSumStatement
import Definitions.hex_e1.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationVectorHomomorphismStatement
import Definitions.hex_51.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteNormOneUnitsTrivialValuationStatement
import Definitions.hex_d1.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicRealPartPropertiesStatement
import Definitions.hex_93.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedStandardValuesAtIntegralStatement
import Definitions.hex_2d.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIntegralUnitShift
import Definitions.hex_31.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralUnitTranslateValuation
import Definitions.hex_92.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnramifiedCharCompUnitsMap
import Definitions.hex_19.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalCharactersTrivialOfNonzeroAverage
import Theorems.hex_7a.hex_95.Thm_GlobalTheory_CompanionTheory_FexTheta_Orth_ct_one
import Theorems.hex_c6.hex_c5.Thm_GlobalTheory_CompanionTheory_FexTheta_Orth_ct_mul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.Orth
open GlobalTheory.CompanionTheory.FexTheta.ProdSum GlobalTheory.CompanionTheory.ThetaUnits
variable {K : Type} [Field K] [NumberField K] {c : HeckeCharacter K} {v : Pl}
open Classical
namespace GlobalTheory.CompanionTheory.FexTheta.Orth
theorem _root_.solution (M : ∀ v : Pl, LM c v) (Sv : Finset Pl) (m : Pl →₀ ℤ) (u : ∀ v : Sv, (Qv v.1)ˣ) :
    ctM M Sv m u = (∏ v ∈ m.support ∪ Sv, (M v).ct (unifUnit (Qv v) ^ (m v))) *
      ∏ v : Sv, (M v.1).ct (u v) := by
  have h1 : ctM M Sv m u = ∏ v ∈ m.support ∪ Sv, ((M v).ct (unifUnit (Qv v) ^ (m v)) *
      (M v).ct (if h : v ∈ Sv then u ⟨v, h⟩ else 1)) :=
    Finset.prod_congr rfl fun v _ => ct_mul _ _ _
  rw [h1, Finset.prod_mul_distrib]
  congr 1
  have h2 : ∏ v ∈ m.support ∪ Sv, (M v).ct (if h : v ∈ Sv then u ⟨v, h⟩ else 1) =
      ∏ v ∈ Sv, (M v).ct (if h : v ∈ Sv then u ⟨v, h⟩ else 1) := by
    symm
    refine Finset.prod_subset Finset.subset_union_right fun v _ hv => ?_
    rw [dif_neg hv, ct_one]
  rw [h2, ← Finset.prod_coe_sort]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [dif_pos v.2]
end GlobalTheory.CompanionTheory.FexTheta.Orth
