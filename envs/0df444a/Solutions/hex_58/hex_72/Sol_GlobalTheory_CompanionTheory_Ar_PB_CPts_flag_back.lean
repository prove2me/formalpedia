-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.CPts.flag_back
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:10:20.847971+00:00
-- url     : https://prove2.me/submissions/4e099ff9-f573-4304-ae9d-cc2fb5c4e43a

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_b5.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishingStatement
import Definitions.hex_a3.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AevalNeZeroOfNotMem
import Definitions.hex_5b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsValueAtOfTorus
import Definitions.hex_76.hex_f8.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_FiniteEtaleSurjectiveOfPullback
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_2c.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartNormPtsA
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_5a.hex_63.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorSumIdentityBaseChangeStatement
import Definitions.hex_79.hex_43.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagValuationNormalizationStatement
import Definitions.hex_4f.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ValuationRingExtensionSpecializationStatement
import Definitions.hex_fc.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_StepRowsInverseNonzeroEntryStatement
import Definitions.hex_1b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenericFlagAlgebraicallyIndependentStatement
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Theorems.hex_25.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_mConeMap_comp
import Theorems.hex_aa.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_regVal_eq
import Theorems.hex_eb.hex_4d.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_isValueAt_ratio
import Theorems.hex_eb.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_mCoordIdeal_le
import Theorems.hex_50.hex_c9.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_mem_mcPts_of_ringHom
import Theorems.hex_90.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_minorIJ_map
import Theorems.hex_5c.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_detFac_ne_zero
import Theorems.hex_d6.hex_4a.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_map_mul_inv_map
import Theorems.hex_01.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_frame_gen
import Theorems.hex_17.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_flag_nonzero
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_92.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_PB_FlagModel_x_chart_ne
import Theorems.hex_80.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_inv
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_19.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorAny_minorIJ_map
import Theorems.hex_6c.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_PB_ValRing_exists_isValueAt
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_05.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_PB_genUp_apply
import Theorems.hex_ae.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_PB_genUp_blockDiag
import Theorems.hex_0d.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_PB_genUp_upper
import Theorems.hex_a2.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_PB_generic_block_matrix_map
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_de.hex_98.Thm_GlobalTheory_T_generic_flag_algebraically_independent
import Theorems.hex_83.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_ComplexAt_algebraMap_apply_de37bb391a59


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CPts
open GlobalTheory.CompanionTheory.Ar.PB.ValRing
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} (M : FlagModel y Ψ N j)
namespace GlobalTheory.CompanionTheory.Ar.PB.CPts
theorem _root_.solution {F : FrameData ι Ψ N M.Ω M.blk} (hF : M.IsFrame F) {z : (Σ k, ι k) → ℂ}
    (hzb : basePart M.blk z ∈ mcPts (mCoordIdeal M.x)) (hG : M.GoodAt F (mCoordIdeal (basePart M.blk z)))
    {h : Ψ → Matrix (Fin N) (Fin N) ℂ} (H : M.IsFlagOf F z h) : z ∈ mcPts (mCoordIdeal y) := by
  have hnz := flag_nonzero M hF hzb hG H
  let A := regRing M.x (basePart M.blk z)
  let val : A →+* ℂ := regVal hzb
  let S := MvPolynomial (UpIdx Ψ N j) Φ
  let L := FractionRing S
  let G' : Ψ → Matrix (Fin N) (Fin N) S := fun τ =>
    ((F.T τ)⁻¹.map (algebraMap M.Ω S)) * ((M.g τ).map (C : Φ →+* S) * genUp Φ N j τ)
  have indep := GlobalTheory.T.generic_flag_algebraically_independent M.Ω Φ Ψ N j M.g F.T M.g_block M.g_indep hF.1
  let iS : MvPolynomial (inertBlockIndex Ψ N j) A →+* S :=
    eval₂Hom ((algebraMap M.Ω S).comp A.subtype) fun q => G' q.1.1 q.1.2.1 q.1.2.2
  have eS : ∀ r, iS r = aeval (fun q : inertBlockIndex Ψ N j => G' q.1.1 q.1.2.1 q.1.2.2) (MvPolynomial.map A.subtype r) := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C a => simp [iS]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p n hp => simp only [map_mul, hp, map_X, aeval_X]; simp [iS]
  have hiS : Function.Injective iS := fun a b e => by
    refine MvPolynomial.map_injective A.subtype Subtype.val_injective
      ((algebraicIndependent_iff_injective_aeval.1 indep) ?_)
    rw [← eS, ← eS, e]
  let i : MvPolynomial (inertBlockIndex Ψ N j) A →+* L := (algebraMap S L).comp iS
  have hi : Function.Injective i := (IsFractionRing.injective S L).comp hiS
  let ρ : MvPolynomial (inertBlockIndex Ψ N j) A →+* ℂ := eval₂Hom val fun q => h q.1.1 q.1.2.1 q.1.2.2
  have hGb : ∀ τ, IsBlockDiag j (G' τ) := fun τ =>
    ((((hF.1 τ).1.inv (hF.1 τ).2.isUnit)).map _).mul (((M.g_block τ).map _).mul (genUp_blockDiag τ))
  have hiG : ∀ τ, (genericBlockMatrix A N j τ).map iS = G' τ := generic_block_matrix_map iS hGb fun q => by simp [iS]
  have hρ : ∀ τ, (genericBlockMatrix A N j τ).map ρ = h τ := generic_block_matrix_map ρ (fun τ => (H.2.1 τ).1) fun q => by simp [ρ]
  let φL : Φ →+* L := (algebraMap S L).comp (C : Φ →+* S)
  have hiC : ∀ a : A, i (C a) = φL (algebraMap M.Ω Φ a) := fun a => by
    show algebraMap S L (iS (C a)) = algebraMap S L (C (algebraMap M.Ω Φ a))
    congr 1
    exact (eval₂Hom_C _ _ _).trans (MvPolynomial.algebraMap_apply ..)
  have key : ∀ k, ∃ (e : L) (t : ℂ) (sv : ι k → MvPolynomial (inertBlockIndex Ψ N j) A), e ≠ 0 ∧ t ≠ 0 ∧
      (∀ m, φL (y ⟨k, m⟩) = e * i (sv m)) ∧ ∀ m, ρ (sv m) = t * z ⟨k, m⟩ := by
    intro k
    by_cases hk : ∀ p, M.blk p ≠ some k
    · let kb : NonPluckerBlocks M.blk := ⟨k, hk⟩
      have hxc : M.x ⟨kb, F.c kb⟩ ≠ 0 := M.x_chart_ne (mCoordIdeal_le hzb) hG kb
      have hzc : basePart M.blk z ⟨kb, F.c kb⟩ = 1 := H.1 kb
      have hv : ∀ m : ι k, IsValueAt M.x (M.x ⟨kb, m⟩ / M.x ⟨kb, F.c kb⟩) (basePart M.blk z)
          (basePart M.blk z ⟨kb, m⟩ / basePart M.blk z ⟨kb, F.c kb⟩) := fun m =>
        isValueAt_ratio hxc (by rw [hzc]; exact one_ne_zero)
      refine ⟨φL (algebraMap M.Ω Φ (M.x ⟨kb, F.c kb⟩)), 1, fun m => C ⟨_, _, hv m⟩, ?_, one_ne_zero, fun m => ?_, fun m => ?_⟩
      · exact (map_ne_zero _).2 ((map_ne_zero _).2 hxc)
      · rw [hiC, ← map_mul, ← map_mul, show y ⟨k, m⟩ = algebraMap M.Ω Φ (M.x ⟨kb, m⟩) from M.y_base ⟨kb, m⟩]
        congr 2
        exact (mul_div_cancel₀ _ hxc).symm
      · have e1 : ρ (C ⟨_, _, hv m⟩) = val ⟨_, _, hv m⟩ := eval₂Hom_C _ _ _
        rw [e1, show val ⟨_, _, hv m⟩ = _ from regVal_eq hzb _ (hv m), hzc, div_one, one_mul]
        rfl
    · push_neg at hk
      obtain ⟨p, hp⟩ := hk
      obtain ⟨a, ha, hz⟩ := H.2.2 p k hp
      let uA : (Σ k, ι k) → Finset (Fin N) → A := fun q I => ⟨F.u q I, exists_isValueAt hzb (hG.2.1 q I).1⟩
      let D : S := ∏ c ∈ stepCols N j p.2, genUp Φ N j p.1 c c
      have hD : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ => by
        rw [show genUp Φ N j p.1 c c = X ⟨(p.1, c, c), le_rfl, Iff.rfl⟩ from
          genUp_apply (⟨(p.1, c, c), le_rfl, Iff.rfl⟩ : UpIdx Ψ N j)]
        exact X_ne_zero _
      have hCam : (C : Φ →+* S).comp (algebraMap M.Ω Φ) = algebraMap M.Ω S :=
        RingHom.ext fun s => (MvPolynomial.algebraMap_apply ..).symm
      have hsv : ∀ m : ι k, i (∑ I, C (uA ⟨k, m⟩ I) * minorIJ (genericBlockMatrix A N j p.1) I (stepCols N j p.2)) =
          algebraMap S L (∑ I, C (algebraMap M.Ω Φ (F.u ⟨k, m⟩ I)) * minorIJ (G' p.1) I (stepCols N j p.2)) := fun m => by
        show algebraMap S L (iS _) = _
        congr 1
        rw [map_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [map_mul, ← minorIJ_map, hiG]
        congr 1
        exact (eval₂Hom_C _ _ _).trans (MvPolynomial.algebraMap_apply ..)
      have hdet : detFac j p.2 (F.T p.1) ≠ 0 := detFac_ne_zero M.j_le p.2 (hF.1 p.1).1 (hF.1 p.1).2
      have hE : (∏ k', M.x ⟨k', F.c k'⟩ ^ M.b p k') ≠ 0 := Finset.prod_ne_zero_iff.2 fun k' _ =>
        zpow_ne_zero _ (M.x_chart_ne (mCoordIdeal_le hzb) hG k')
      have hdetL : φL (algebraMap M.Ω Φ (detFac j p.2 (F.T p.1))) ≠ 0 := (map_ne_zero _).2 ((map_ne_zero _).2 hdet)
      have hEL : φL (algebraMap M.Ω Φ (∏ k', M.x ⟨k', F.c k'⟩ ^ M.b p k')) ≠ 0 := (map_ne_zero _).2 ((map_ne_zero _).2 hE)
      have hDL : algebraMap S L D ≠ 0 := fun e => hD (IsFractionRing.injective S L (by rw [e, map_zero]))
      refine ⟨φL (algebraMap M.Ω Φ (∏ k', M.x ⟨k', F.c k'⟩ ^ M.b p k')) /
          (φL (algebraMap M.Ω Φ (detFac j p.2 (F.T p.1))) * algebraMap S L D), a⁻¹,
        fun m => ∑ I, C (uA ⟨k, m⟩ I) * minorIJ (genericBlockMatrix A N j p.1) I (stepCols N j p.2),
        div_ne_zero hEL (mul_ne_zero hdetL hDL), inv_ne_zero ha, fun m => ?_, fun m => ?_⟩
      · have rel := frame_gen M hF (C : Φ →+* S) hp m (hGb p.1) (genUp_blockDiag p.1) (genUp_upper p.1)
          (by rw [hCam]; exact map_mul_inv_map _ (hF.1 p.1).2 _)
        have rel' := congrArg (algebraMap S L) rel
        rw [map_mul, map_mul, map_mul] at rel'
        rw [hsv, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hdetL hDL)]
        refine Eq.trans ?_ (rel'.trans ?_)
        · show _ = φL _ * algebraMap S L D * φL _
          ring
        · rfl
      · rw [map_sum, hz m, inv_mul_cancel_left₀ ha]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [map_mul, ← minorIJ_map, hρ]
        congr 1
        exact eval₂Hom_C _ _ _
  choose e t sv he ht has hv using key
  have hz' : z ∈ mcPts (mCoordIdeal (fun q : Σ k, ι k => φL (y q))) :=
    mem_mcPts_of_ringHom i hi ρ _ (fun q => sv q.1 q.2) e t z hnz he ht (fun q => has q.1 q.2) fun q => hv q.1 q.2
  refine ⟨hnz, fun f hf => hz'.2 f ?_⟩
  have h0 : mConeMap y f = 0 := hf
  show mConeMap (φL ∘ y) f = 0
  rw [mConeMap_comp, h0, map_zero]
end GlobalTheory.CompanionTheory.Ar.PB.CPts
