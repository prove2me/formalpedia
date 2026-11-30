-- Prove2me | solution 1 for PositivityTheory.Xgn.ModelPushforward.Setup.finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:59:09.850103+00:00
-- url     : https://prove2.me/submissions/61a65575-c3a9-43ff-a297-f68f81a597bb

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
import Theorems.hex_f2.hex_0b.Thm_PositivityTheory_Xgn_ModelPushforward_dehom_eq
import Theorems.hex_26.hex_15.Thm_PositivityTheory_Xgn_ModelPushforward_powMonomial_notMem
import Theorems.hex_17.hex_be.Thm_PositivityTheory_Xgn_ModelPushforward_Setup_prime
import Theorems.hex_35.hex_c2.Thm_PositivityTheory_Xgn_ModelPushforward_Setup_exists_van
import Theorems.hex_cd.hex_67.Thm_PositivityTheory_Xgn_ModelPushforward_Setup_max_eq
import Theorems.hex_d6.hex_12.Thm_PositivityTheory_Xgn_ModelPushforward_finite_subring
import Theorems.hex_aa.hex_7e.Thm_PositivityTheory_Xgn_ModelPushforward_homX
import Theorems.hex_2d.hex_47.Thm_PositivityTheory_Xgn_ModelPushforward_Setup_frac
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_d6.hex_80.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isMultiHomog_powMonomial_71414389f897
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
  {φ : MRing ι R →+* L} {𝒲 : Set (Ideal (MRing ι R))} {P : Ideal (MRing ι R)}
namespace PositivityTheory.Xgn.ModelPushforward
namespace Setup
theorem _root_.solution (S : Setup φ P 𝒲) (hne : 𝒲.Nonempty) {A : Subring L} (h : A ≤ loc φ 𝒲)
    (hC : ∀ r, φ (C r) ∈ A) (hint : letI := inclAlg h; Algebra.IsIntegral A (loc φ 𝒲)) :
    letI := inclAlg h
    Module.Finite A (loc φ 𝒲) := by
  have : Finite 𝒲 := S.fin.to_subtype
  choose 𝔪 hp hv using fun W : 𝒲 => S.exists_van W.2
  choose c hc using fun W : 𝒲 => (S.mpW W.1 W.2).relevant
  have hc0 : ∀ W k, φ (X ⟨k, c W k⟩) ≠ 0 := fun W k => S.ne W.2 (homX _) (hc W k)
  have hrat : ∀ (W : 𝒲) (v : Σ k, ι k), φ (X v) / φ (X ⟨v.1, c W v.1⟩) ∈ loc φ {W.1} := fun W v =>
    Rep.mem (F := X v) (G := X ⟨v.1, c W v.1⟩) ⟨⟨_, homX v, homX ⟨v.1, c W v.1⟩⟩, hc0 W v.1,
      fun _ h => h ▸ hc W v.1, rfl⟩
  choose a s hs has using fun (W : 𝒲) v => S.frac W.2 (hv W) _ (hrat W v)
  set T : Set L := Set.range (fun p : 𝒲 × (Σ k, ι k) => (a p.1 p.2 : L)) ∪
    Set.range (fun p : 𝒲 × (Σ k, ι k) => (s p.1 p.2 : L)) with hT
  have hTB : T ⊆ loc φ 𝒲 := by
    rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · exact (a p.1 p.2).2
    · exact (s p.1 p.2).2
  refine finite_subring h hint T ((Set.finite_range _).union (Set.finite_range _)) hTB ?_
  intro M hM b
  set D := Subring.closure ((A : Set L) ∪ T)
  have hDB : D ≤ loc φ 𝒲 := Subring.closure_le.mpr (Set.union_subset h hTB)
  obtain ⟨W, rfl⟩ := S.max_eq hne 𝔪 hp hv M hM
  have hnm : ∀ {x y : loc φ 𝒲}, x ∉ 𝔪 W → y ∉ 𝔪 W → x * y ∉ 𝔪 W :=
    fun hx hy hxy => ((hp W).mem_or_mem hxy).elim hx hy
  have claim : ∀ p, ∃ d : loc φ 𝒲, d ∉ 𝔪 W ∧ (d : L) ∈ D ∧ (d : L) * dehom φ (c W) p ∈ D := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      refine ⟨1, (Ideal.ne_top_iff_one _).mp (hp W).ne_top, D.one_mem, ?_⟩
      rw [OneMemClass.coe_one, one_mul, dehom, eval₂Hom_C]
      exact Subring.subset_closure (Or.inl (hC r))
    | add p q hp hq =>
      obtain ⟨d, h1, h2, h3⟩ := hp
      obtain ⟨d', h1', h2', h3'⟩ := hq
      refine ⟨d * d', hnm h1 h1', D.mul_mem h2 h2', ?_⟩
      have e : ((d * d' : loc φ 𝒲) : L) * dehom φ (c W) (p + q) =
          (d : L) * dehom φ (c W) p * d' + d * (d' * dehom φ (c W) q) := by
        rw [map_add, Subring.coe_mul]; ring
      rw [e]
      exact D.add_mem (D.mul_mem h3 h2') (D.mul_mem h2 h3')
    | mul_X p v hp =>
      obtain ⟨d, h1, h2, h3⟩ := hp
      refine ⟨d * s W v, hnm h1 (hs W v), D.mul_mem h2
        (Subring.subset_closure (Or.inr (Or.inr ⟨(W, v), rfl⟩))), ?_⟩
      have e : ((d * s W v : loc φ 𝒲) : L) * dehom φ (c W) (p * X v) =
          (d : L) * dehom φ (c W) p * a W v := by
        rw [map_mul, Subring.coe_mul, ← has W v]
        simp only [dehom, eval₂Hom_X']
        ring
      rw [e]
      exact D.mul_mem h3 (Subring.subset_closure (Or.inr (Or.inl ⟨(W, v), rfl⟩)))
  obtain ⟨F, G, hr⟩ := (mem_loc S.prime).mp b.2
  obtain ⟨e, hF, hG⟩ := hr.hom
  obtain ⟨d, h1, h2, h3⟩ := claim F
  obtain ⟨d', h1', h2', h3'⟩ := claim G
  have hm0 : φ (powMonomial e (c W)) ≠ 0 := S.ne W.2 (isMultiHomog_powMonomial e _)
    (powMonomial_notMem (S.prime _ W.2) (hc W) e)
  have hy : Rep φ 𝒲 _ (powMonomial e (c W)) G :=
    ⟨⟨e, isMultiHomog_powMonomial e _, hG⟩, hr.ne, hr.avoid, rfl⟩
  have hG0 := hr.ne
  refine ⟨d * ⟨_, hDB h3'⟩, D.mul_mem h2 h3', hnm h1 fun hx => h1' ?_, ?_⟩
  · have e1 : d' = ⟨_, hDB h3'⟩ * ⟨_, hy.mem⟩ := by
      apply Subtype.ext
      change (d' : L) = (d' : L) * dehom φ (c W) G * (φ (powMonomial e (c W)) / φ G)
      rw [dehom_eq (hc0 W) hG]
      field_simp
    rw [e1]
    exact Ideal.mul_mem_right _ _ hx
  · have e2 : ((d * ⟨_, hDB h3'⟩ : loc φ 𝒲) : L) * b = d' * (d * dehom φ (c W) F) := by
      change (d : L) * ((d' : L) * dehom φ (c W) G) * b = _
      rw [hr.eq, dehom_eq (hc0 W) hG, dehom_eq (hc0 W) hF]
      field_simp
    rw [e2]
    exact D.mul_mem h2' h3
end Setup
end PositivityTheory.Xgn.ModelPushforward
