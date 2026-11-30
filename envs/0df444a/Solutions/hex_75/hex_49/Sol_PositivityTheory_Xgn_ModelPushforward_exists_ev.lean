-- Prove2me | solution 1 for PositivityTheory.Xgn.ModelPushforward.exists_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:40:18.94506+00:00
-- url     : https://prove2.me/submissions/53f75537-1baf-4e24-b965-2fbf386fdc8d

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_4e.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpVerticalFibre
import Definitions.hex_85.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDim
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_5a.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericDimGe
import Definitions.hex_35.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFiniteBirationalLength
import Definitions.hex_f0.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleFiniteSupport
import Definitions.hex_df.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_ContractRelevant
import Definitions.hex_de.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PSemilocalFiniteRank
import Definitions.hex_14.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjectionFormulaDegree
import Definitions.hex_0d.hex_25.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSDivcyclehomloc
import Definitions.hex_7e.hex_1d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ModelPushforwardFibreDegree
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.ModelPushforward
noncomputable section
variable {R : Type} [CommRing R] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {L : Type} [Field L]
variable {φ : MRing ι R →+* L} {𝒲 : Set (Ideal (MRing ι R))}
omit [Fintype K] [∀ k, Fintype (ι k)]
namespace PositivityTheory.Xgn.ModelPushforward
theorem _root_.solution (hp : ∀ W ∈ 𝒲, W.IsPrime) {E : Type} [Field E] (ψ : MRing ι R →+* E)
    (h0 : ∀ F b, IsMultiHomog F b → φ F = 0 → ψ F = 0)
    (h1 : ∀ G b, IsMultiHomog G b → φ G ≠ 0 → (∀ W ∈ 𝒲, G ∉ W) → ψ G ≠ 0) :
    ∃ e : loc φ 𝒲 →+* E, ∀ (z : loc φ 𝒲) F G, Rep φ 𝒲 z F G → e z = ψ F / ψ G := by
  have hne : ∀ {z F G}, Rep φ 𝒲 z F G → ψ G ≠ 0 := fun h => by
    obtain ⟨b, -, hG⟩ := h.hom
    exact h1 _ b hG h.ne h.avoid
  have wd : ∀ {z F G F' G'}, Rep φ 𝒲 z F G → Rep φ 𝒲 z F' G' → ψ F / ψ G = ψ F' / ψ G' := by
    intro z F G F' G' h h'
    obtain ⟨b, hF, hG⟩ := h.hom
    obtain ⟨b', hF', hG'⟩ := h'.hom
    have e := h.eq.symm.trans h'.eq
    rw [div_eq_div_iff h.ne h'.ne] at e
    rw [div_eq_div_iff (hne h) (hne h'), ← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub]
    refine h0 _ (b + b') ?_ (by rw [map_sub, map_mul, map_mul, e, sub_self])
    refine (weightedHomogeneousSubmodule R (blockWeight ι) (b + b')).sub_mem
      (IsWeightedHomogeneous.mul hF hG') ?_
    rw [add_comm]
    exact IsWeightedHomogeneous.mul hF' hG
  choose Fz Gz hz using fun z : loc φ 𝒲 => (mem_loc hp).mp z.2
  refine ⟨{ toFun := fun z => ψ (Fz z) / ψ (Gz z), map_one' := ?_, map_mul' := ?_,
            map_zero' := ?_, map_add' := ?_ }, fun z F G h => wd (hz z) h⟩
  · rw [wd (hz 1) (show Rep φ 𝒲 _ (C 1) 1 by simpa using rep_C (φ := φ) hp 1)]; simp
  · intro a b
    rw [wd (hz (a * b)) ((hz a).mul hp (hz b)), map_mul, map_mul, div_mul_div_comm]
  · rw [wd (hz 0) (show Rep φ 𝒲 _ (C 0) 1 by simpa using rep_C (φ := φ) hp 0)]; simp
  · intro a b
    rw [wd (hz (a + b)) ((hz a).add hp (hz b)), map_add, map_mul, map_mul, map_mul,
      div_add_div _ _ (hne (hz a)) (hne (hz b))]
end PositivityTheory.Xgn.ModelPushforward
