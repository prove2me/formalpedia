-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.NGUnimod_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:59:38.22414+00:00
-- url     : https://prove2.me/submissions/f03de0bf-0346-4315-91ac-e97d663cf74a

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Theorems.hex_20.hex_ca.Thm_Formalism_MainNotions_KappaEndpoints_ng_img_mul
import Theorems.hex_d4.hex_97.Thm_Formalism_MainNotions_KappaEndpoints_ng_img_one
import Theorems.hex_44.hex_cb.Thm_Formalism_MainNotions_KappaEndpoints_ng_img_mono
import Theorems.hex_9b.hex_27.Thm_Formalism_MainNotions_KappaEndpoints_ng_mem_Aut
import Theorems.hex_7b.hex_71.Thm_Formalism_MainNotions_KappaEndpoints_mem_normaliser_iff_stabiliser
import Theorems.hex_96.hex_87.Thm_Formalism_MainNotions_KappaEndpoints_ngu_group
import Theorems.hex_03.hex_2b.Thm_Formalism_MainNotions_KappaEndpoints_ngu_smulO
import Theorems.hex_1b.hex_60.Thm_Formalism_MainNotions_KappaEndpoints_ngu_finRep
import Theorems.hex_17.hex_e4.Thm_Formalism_MainNotions_KappaEndpoints_ngu_congr_index
import Theorems.hex_f2.hex_ef.Thm_Formalism_MainNotions_KappaEndpoints_ngu_stab
import Theorems.hex_b7.hex_d1.Thm_Formalism_MainNotions_KappaEndpoints_ngu_span_smul
import Theorems.hex_13.hex_ca.Thm_Formalism_MainNotions_KappaEndpoints_ngu_img_le
import Theorems.hex_f3.hex_1a.Thm_Formalism_MainNotions_KappaEndpoints_ngu_frame
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ea.hex_67.Thm_Formalism_MainNotions_BridgeLemma_N_row
import Theorems.hex_72.hex_db.Thm_Formalism_MainNotions_BridgeLemma_mem_NSet_of_mem_N
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_38.hex_5c.Thm_Formalism_MainNotions_LocalModelPeriodLattices_O_top
import Theorems.hex_93.hex_8d.Thm_Formalism_MainNotions_LocalModelPeriodLattices_algebraMap_mem_O


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.MainNotions.S.LocNG
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S.Loc ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} {P : FPair H r}
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (hOK : M.OK) (hX : H.Xp P.A.f ⊓ H.Xp P.B.f = ⊥) : NGUnimod P := by
  classical
  intro s hs
  have := hOK.loc
  have := hOK.char0
  have := Formalism.MainNotions.LocalModelPeriodLattices.top_of_OK M hOK
  obtain ⟨-, -, hden⟩ := Formalism.MainNotions.LocalModelPeriodLattices.O_top M.L
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  have hπ0 : (π : F) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  have hs' : s⁻¹ ∈ P.St := P.St.inv_mem hs
  choose rA a1 a2 a3 using N_row P.A (mem_NSet_of_mem_N P.A hs.1)
  choose rB b1 b2 b3 using N_row P.B (mem_NSet_of_mem_N P.B hs.2)
  choose rA' a1' a2' a3' using N_row P.A (mem_NSet_of_mem_N P.A hs'.1)
  choose rB' b1' b2' b3' using N_row P.B (mem_NSet_of_mem_N P.B hs'.2)
  choose mk hmk using fun p : Fin 4 × Fin (r + 1) × Fin (r + 1) => hden π hπ ((![rA, rB, rA', rB'] p.1) p.2.1 p.2.2)
  obtain ⟨k, hk⟩ : ∃ k, k = Finset.univ.sup mk := ⟨_, rfl⟩
  have hkk : ∀ p : Fin 4 × Fin (r + 1) × Fin (r + 1),
      algebraMap F E (π : F) ^ k * ((![rA, rB, rA', rB'] p.1) p.2.1 p.2.2) ∈ M.L.O := fun p =>
    hmk p k (hk ▸ Finset.le_sup (Finset.mem_univ p))
  obtain ⟨c, hc⟩ : ∃ c, c = algebraMap F E (π : F) ^ k := ⟨_, rfl⟩
  rw [← hc] at hkk
  have hcO : c ∈ M.L.O := hc ▸ M.L.O.pow_mem (Formalism.MainNotions.LocalModelPeriodLattices.algebraMap_mem_O M.L π) k
  obtain ⟨m1, hm1⟩ : ∃ m1 : Fin (r + 1) ⊕ Fin (r + 1) → V,
      m1 = Sum.elim (fun b : Fin (r + 1) => c ^ (b : ℕ) • P.A.f b) (fun b : Fin (r + 1) => c ^ (b : ℕ) • P.B.f b) :=
    ⟨_, rfl⟩
  obtain ⟨M1, hM1⟩ : ∃ M1, M1 = Submodule.span M.L.O (Set.range m1) := ⟨_, rfl⟩
  obtain ⟨M0, hM0⟩ : ∃ M0, M0 = Submodule.span M.L.O (Set.range (Sum.elim P.A.f P.B.f)) := ⟨_, rfl⟩
  have hgA : ∀ i : Fin (r + 1), c ^ (i : ℕ) • P.A.f i ∈ M1 := fun i => by
    rw [hM1]; exact Submodule.subset_span ⟨Sum.inl i, by rw [hm1]; rfl⟩
  have hgB : ∀ i : Fin (r + 1), c ^ (i : ℕ) • P.B.f i ∈ M1 := fun i => by
    rw [hM1]; exact Submodule.subset_span ⟨Sum.inr i, by rw [hm1]; rfl⟩
  have hle : ∀ g : V ≃ₗ[E] V, (∀ b : Fin (r + 1), g (c ^ (b : ℕ) • P.A.f b) ∈ M1) →
      (∀ b : Fin (r + 1), g (c ^ (b : ℕ) • P.B.f b) ∈ M1) →
      img g M1 ≤ M1 := by
    intro g hA hB
    rw [hM1]
    refine ngu_img_le m1 g _ (fun j => ?_)
    rw [← hM1, hm1]
    rcases j with b | b
    · exact hA b
    · exact hB b
  have hs1 : img s M1 ≤ M1 := hle s
    (ngu_frame P.A.f s rA a1 a2 a3 c hcO (fun b i => hkk (0, b, i)) M1 hgA)
    (ngu_frame P.B.f s rB b1 b2 b3 c hcO (fun b i => hkk (1, b, i)) M1 hgB)
  have hs2 : img s⁻¹ M1 ≤ M1 := hle s⁻¹
    (ngu_frame P.A.f s⁻¹ rA' a1' a2' a3' c hcO (fun b i => hkk (2, b, i)) M1 hgA)
    (ngu_frame P.B.f s⁻¹ rB' b1' b2' b3' c hcO (fun b i => hkk (3, b, i)) M1 hgB)
  have hsM1 : img s M1 = M1 := by
    refine le_antisymm hs1 ?_
    have h := ng_img_mono s hs2
    rwa [← ng_img_mul, mul_inv_cancel, ng_img_one] at h
  obtain ⟨d, hd⟩ : ∃ d, d = c ^ r := ⟨_, rfl⟩
  have hdO : d ∈ M.L.O := hd ▸ M.L.O.pow_mem hcO r
  have hdd : (algebraMap F E (π : F)⁻¹ ^ k) ^ r * d = 1 := by
    rw [hd, hc, ← mul_pow, ← mul_pow, ← map_mul, inv_mul_cancel₀ hπ0, map_one, one_pow, one_pow]
  have h01 : ∀ x ∈ M0, d • x ∈ M1 := by
    rw [hM0]
    refine ngu_span_smul _ d M1 (fun j => ?_)
    have hpow : ∀ b : Fin (r + 1), d = c ^ (r - (b : ℕ)) * c ^ (b : ℕ) := fun b => by
      rw [hd, ← pow_add]; congr 1; have := b.2; omega
    rcases j with b | b
    · show d • P.A.f b ∈ M1
      rw [hpow b, mul_smul]; exact ngu_smulO M1 (M.L.O.pow_mem hcO _) (hgA b)
    · show d • P.B.f b ∈ M1
      rw [hpow b, mul_smul]; exact ngu_smulO M1 (M.L.O.pow_mem hcO _) (hgB b)
  have h10 : ∀ x ∈ M1, d • x ∈ M0 := by
    rw [hM1]
    refine ngu_span_smul _ d M0 (fun j => ?_)
    rw [hm1]
    rcases j with b | b
    · show d • (c ^ (b : ℕ) • P.A.f b) ∈ M0
      exact ngu_smulO M0 hdO (ngu_smulO M0 (M.L.O.pow_mem hcO _) (hM0 ▸ Submodule.subset_span ⟨Sum.inl b, rfl⟩))
    · show d • (c ^ (b : ℕ) • P.B.f b) ∈ M0
      exact ngu_smulO M0 hdO (ngu_smulO M0 (M.L.O.pow_mem hcO _) (hM0 ▸ Submodule.subset_span ⟨Sum.inr b, rfl⟩))
  have hfin : NguFinRep M (d * d) := by
    have e : d * d = algebraMap F E ((((π ^ k) ^ r * (π ^ k) ^ r : 𝒪[F])) : F) := by
      rw [hd, hc, Subring.coe_mul, Subring.coe_pow, Subring.coe_pow, map_mul, map_pow, map_pow]
    rw [e]
    refine ngu_finRep hOK _ ?_
    rw [Subring.coe_mul, Subring.coe_pow, Subring.coe_pow]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hπ0)) (pow_ne_zero _ (pow_ne_zero _ hπ0))
  have hK0 : P.K0 = P.St ⊓ Aut M0 := by
    ext κ
    rw [mem_normaliser_iff_stabiliser hX, Subgroup.mem_inf, ng_mem_Aut, hM0]
    rfl
  refine ngu_group P.K0 (P.St ⊓ Aut M1) s ⟨hs, ng_mem_Aut.2 hsM1⟩ ?_ ?_
  · rw [hK0, hM0]
    refine ngu_congr_index _ (d * d) hfin P.St _ (fun κ hκ hcg => ?_)
    rw [← hM0] at hκ hcg
    exact ⟨hκ.1, ng_mem_Aut.2 (ngu_stab hdd h10 h01 (ng_mem_Aut.1 hκ.2) hcg)⟩
  · rw [hK0]
    conv => enter [1, 2]; rw [hM1]
    refine ngu_congr_index _ (d * d) hfin P.St _ (fun κ hκ hcg => ?_)
    rw [← hM1] at hκ hcg
    exact ⟨hκ.1, ng_mem_Aut.2 (ngu_stab hdd h01 h10 (ng_mem_Aut.1 hκ.2) hcg)⟩
end Formalism.MainNotions.KappaEndpoints
