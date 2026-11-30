-- Prove2me | solution 1 for GlobalTheory.ReducedGram.exists_reduced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:58:13.342486+00:00
-- url     : https://prove2.me/submissions/bcd10e6b-55d0-4dfc-a59a-298dfbe07621

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_a3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoveringOHolds
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeIntegralUnipotentStabilizerOfTerm
import Definitions.hex_2d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsZEquivGramBoundedMinors
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_86.hex_7d.Thm_Formalism_HermitianLatticeCounting_Final_LatticeSumBounds_minorBound
import Theorems.hex_99.hex_16.Thm_Formalism_HermitianLatticeCounting_P_leadingMinorTriangularInvariant
import Theorems.hex_63.hex_36.Thm_Formalism_HermitianLatticeCounting_P_unitriangularReduction
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_43.hex_0a.Thm_GlobalTheory_LoopC_CovTerm_minor_pt_le
import Theorems.hex_36.hex_2b.Thm_GlobalTheory_coveringO_holds
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
open NumberField Module Matrix Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Classical
namespace GlobalTheory.ReducedGram
open NumberField Module Matrix in
open scoped Classical in
private lemma upperUnitriangular_mul_apply_of_le {R : Type} [CommRing R] {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) R) (hA0 : ∀ i j, j < i → A i j = 0) (hA1 : ∀ i, A i i = 1)
    (hB0 : ∀ i j, j < i → B i j = 0) (hB1 : ∀ i, B i i = 1) {i j : Fin N} (h : j ≤ i) :
    (A * B) i j = if i = j then 1 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · split_ifs with hij
    · subst hij
      rw [hA1, hB1, one_mul]
    · rw [hA1, one_mul]
      exact hB0 i j (lt_of_le_of_ne h (fun e => hij e.symm))
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with hki | hik
    · rw [hA0 i k hki, zero_mul]
    · rw [hB0 k j (lt_of_le_of_lt h hik), mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi
open NumberField Module Matrix in
open scoped Classical in
private lemma exists_integral_unitriangular_reduction {K : Type} [Field K] [NumberField K]
    (hK : ∀ w : InfinitePlace K, w.IsComplex) {N : ℕ} (V : Matrix (Fin N) (Fin N) K)
    (hV0 : ∀ i j, j < i → V i j = 0) (hV1 : ∀ i, V i i = 1) :
    ∃ m : Matrix (Fin N) (Fin N) (𝓞 K), (∀ i j, j < i → m i j = 0) ∧ (∀ i, m i i = 1) ∧
      ∀ (τ : K →+* ℂ) (i j : Fin N), ‖τ ((V * m.map (fun x : 𝓞 K => (x : K))) i j)‖ ≤
        max 1 (Real.sqrt (finrank ℚ K) * |(discr K : ℝ)| ^ (1 / (finrank ℚ K : ℝ))) := by
  set c := Real.sqrt (finrank ℚ K) * |(discr K : ℝ)| ^ (1 / (finrank ℚ K : ℝ)) with hc_def
  let φ : K →+* (InfinitePlace K → ℂ) := Pi.ringHom fun w => w.embedding
  let O : Subring (InfinitePlace K → ℂ) := (φ.comp (algebraMap (𝓞 K) K)).range
  let FF : Set (InfinitePlace K → ℂ) := {x | ∀ w, ‖x w‖ ≤ c}
  have hφ : ∀ (x : K) (w : InfinitePlace K), φ x w = w.embedding x := fun _ _ => rfl
  have hcov : ∀ x : InfinitePlace K → ℂ, ∃ a ∈ O, x + a ∈ FF := by
    intro x
    obtain ⟨a, ha⟩ := _root_.GlobalTheory.coveringO_holds K hK (fun w => -x w)
    refine ⟨φ (a : K), ⟨a, rfl⟩, fun w => ?_⟩
    have e : (x + φ (a : K)) w = -(-x w - w.embedding (a : K)) := by
      rw [Pi.add_apply, hφ]
      ring
    rw [e, norm_neg]
    exact ha w
  obtain ⟨n, hn1, hn0, hnO, hnF⟩ := _root_.Formalism.HermitianLatticeCounting.P.unitriangularReduction (InfinitePlace K → ℂ) O FF N (V.map φ) hcov
    (fun i => by simp [hV1]) (fun i j h => by simp [hV0 i j h])
  have hlift : ∀ i j, ∃ a : 𝓞 K, φ (a : K) = n i j := by
    intro i j
    obtain ⟨a, ha⟩ := hnO i j
    exact ⟨a, ha⟩
  choose m₀ hm₀ using hlift
  let m : Matrix (Fin N) (Fin N) (𝓞 K) := Matrix.of m₀
  have hm : ∀ i j, φ (m i j : K) = n i j := hm₀
  have hinj : ∀ a b : 𝓞 K, φ (a : K) = φ (b : K) → a = b := fun a b h =>
    RingOfIntegers.coe_injective (φ.injective h)
  have hm0 : ∀ i j, j < i → m i j = 0 := fun i j h =>
    hinj _ _ (by rw [hm, hn0 i j h]; simp)
  have hm1 : ∀ i, m i i = 1 := fun i => hinj _ _ (by rw [hm, hn1]; simp)
  refine ⟨m, hm0, hm1, ?_⟩
  have hn : n = (m.map (fun x : 𝓞 K => (x : K))).map φ := by
    exact Matrix.ext fun i j => (hm i j).symm
  have hprod : V.map φ * n = (V * m.map (fun x : 𝓞 K => (x : K))).map φ := by
    rw [hn, Matrix.map_mul]
  have key : ∀ (i j : Fin N) (w : InfinitePlace K),
      ‖w.embedding ((V * m.map (fun x : 𝓞 K => (x : K))) i j)‖ ≤ max 1 c := by
    intro i j w
    rcases lt_or_ge i j with hij | hji
    · have h := hnF i j hij w
      rw [hprod, Matrix.map_apply, hφ] at h
      exact le_max_of_le_right h
    · rw [upperUnitriangular_mul_apply_of_le V _ hV0 hV1
        (fun a b h => by simp [hm0 a b h]) (fun a => by simp [hm1 a]) hji]
      split_ifs <;> simp
  intro τ i j
  rw [← InfinitePlace.apply, ← InfinitePlace.norm_embedding_eq]
  exact key i j _
open NumberField Module Matrix in
open scoped Classical in
private lemma det_submatrix_mul_diagonal {R : Type} [CommRing R] {N t : ℕ}
    (X : Matrix (Fin N) (Fin N) R) (s : Fin N → R) (I J : Fin t → Fin N) :
    ((X * diagonal s).submatrix I J).det = (X.submatrix I J).det * ∏ k, s (J k) := by
  have hsub : (X * diagonal s).submatrix I J = X.submatrix I J * diagonal (fun k => s (J k)) := by
    ext a b
    simp [Matrix.mul_diagonal]
  rw [hsub, det_mul, det_diagonal]
end GlobalTheory.ReducedGram
end

set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Classical
open GlobalTheory GlobalTheory.ReducedGram
open NumberField Module Matrix
open scoped Classical
namespace GlobalTheory.ReducedGram
namespace _root_.GlobalTheory.ReducedGram
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K],
    (∀ w : InfinitePlace K, w.IsComplex) → ∀ (r : ℕ) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) K)
    (p : _root_.Formalism.MainNotions.S.Point K (r + 1)), _root_.Formalism.MainNotions.S.IsInCell (_root_.Formalism.MainNotions.S.ZhatOM Z) p →
    ∃ Z₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) K, _root_.Formalism.MainNotions.S.Lat.ZEquiv Z Z₂ ∧
      ∀ (τ : K →+* ℂ) (t : ℕ) (I J : Fin t → Fin (r + 1)),
        ‖τ (Z₂.submatrix I J).det‖ ≤ 4 ^ (r + 1) * (((r + 1).factorial : ℕ) : ℝ) ^ 2 *
          (Real.sqrt (finrank ℚ K) * |(discr K : ℝ)| ^ (1 / (finrank ℚ K : ℝ))) ^ (2 * (r + 1)) *
          ∏ l ∈ Finset.Icc 1 (r + 1),
            (max 1 ‖τ (_root_.Formalism.MainNotions.S.leadMinorE Z l)‖ * max 1 ‖τ (_root_.Formalism.MainNotions.S.leadMinorE Z l)‖⁻¹) := by
  intro K _ _ hK r Z p hcell
  set c := Real.sqrt (finrank ℚ K) * |(discr K : ℝ)| ^ (1 / (finrank ℚ K : ℝ)) with hc_def
  have hc : 1 ≤ c := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (finrank ℚ K) := by
      rw [Real.one_le_sqrt]
      exact_mod_cast Module.finrank_pos
    have h2 : (1 : ℝ) ≤ |(discr K : ℝ)| ^ (1 / (finrank ℚ K : ℝ)) := by
      apply Real.one_le_rpow
      · have hd : discr K ≠ 0 := discr_ne_zero K
        have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs hd
        exact_mod_cast this
      · positivity
    nlinarith
  have hmax : max 1 c = c := max_eq_right hc
  unfold _root_.Formalism.MainNotions.S.IsInCell at hcell
  obtain ⟨L, U, hL, hU, hZ⟩ := hcell
  unfold _root_.Formalism.MainNotions.S.IsLoUni at hL
  unfold _root_.Formalism.MainNotions.S.IsUpUni at hU
  set P := _root_.Formalism.MainNotions.S.ptMat p with hP
  let s : Fin (r + 1) → K := fun b => (-1) ^ (r - (b : ℕ))
  have hss : ∀ b, s b * s b = 1 := by
    intro b
    simp only [s, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hDD : diagonal s * diagonal s = 1 := by
    rw [diagonal_mul_diagonal]
    simp only [hss]
    exact diagonal_one
  have hZD : Z = _root_.Formalism.MainNotions.S.ZhatOM Z * diagonal s := by
    ext a b
    simp only [_root_.Formalism.MainNotions.S.ZhatOM, mul_diagonal, s]
    linear_combination (-Z a b) * hss b
  have hZD' : Z = L * P * U * diagonal s := by
    rw [← hZ]
    exact hZD
  let V := diagonal s * U * diagonal s
  have hVapp : ∀ i j, V i j = s i * U i j * s j := by
    intro i j
    simp [V, mul_diagonal, diagonal_mul]
  have hV0 : ∀ i j, j < i → V i j = 0 := fun i j h => by rw [hVapp, (hU i j).1 h]; ring
  have hV1 : ∀ i, V i i = 1 := fun i => by
    rw [hVapp, (hU i i).2 rfl, mul_one, hss]
  have hZeq : Z = L * (P * diagonal s) * V := by
    rw [hZD']
    calc L * P * U * diagonal s = L * P * (diagonal s * diagonal s) * U * diagonal s := by
          rw [hDD, Matrix.mul_one]
      _ = L * (P * diagonal s) * V := by simp only [V, Matrix.mul_assoc]
  obtain ⟨m, hm0, hm1, hmb⟩ := exists_integral_unitriangular_reduction hK V hV0 hV1
  obtain ⟨m', hm'0, hm'1, hm'b⟩ := exists_integral_unitriangular_reduction hK Lᵀ
    (fun i j h => by rw [transpose_apply]; exact (hL j i).1 h)
    (fun i => by rw [transpose_apply]; exact (hL i i).2 rfl)
  rw [hmax] at hmb hm'b
  let A := m'ᵀ.map (fun x : 𝓞 K => (x : K)) * L
  let B := V * m.map (fun x : 𝓞 K => (x : K))
  let W := P * diagonal s
  refine ⟨A * W * B, ⟨m'ᵀ, m, fun a b h => hm'0 b a h, fun a => hm'1 a, hm0, hm1, ?_⟩, ?_⟩
  · simp only [A, B, W]
    rw [hZeq]
    simp only [Matrix.mul_assoc, transpose_map]
  intro τ t I J
  have hmin : ∀ (X : Matrix (Fin (r + 1)) (Fin (r + 1)) K) (t : ℕ) (I J : Fin t → Fin (r + 1)),
      ((X.map τ).submatrix I J).det = τ ((X.submatrix I J).det) := by
    intro X t I J
    rw [RingHom.map_det]
    rfl
  have hsign : ∀ (t : ℕ) (J : Fin t → Fin (r + 1)), ‖τ (∏ k, s (J k))‖ = 1 := by
    intro t J
    rw [map_prod, norm_prod]
    simp [s]
  have hA : ∀ i j, ‖(A.map τ) i j‖ ≤ c := by
    intro i j
    have hAt : A = (Lᵀ * m'.map (fun x : 𝓞 K => (x : K)))ᵀ := by
      simp only [A, transpose_mul, transpose_transpose, transpose_map]
    rw [Matrix.map_apply, hAt, transpose_apply]
    exact hm'b τ j i
  have hB : ∀ i j, ‖(B.map τ) i j‖ ≤ c := fun i j => hmb τ i j
  set Pb := ∏ l ∈ Finset.range (r + 1), _root_.GlobalTheory.LoopC.CovTerm.gg2 ‖τ (_root_.Formalism.MainNotions.S.leadMinorE P (l + 1))‖ with hPb
  have hW : ∀ (t : ℕ) (I J : Fin t → Fin (r + 1)), ‖((W.map τ).submatrix I J).det‖ ≤ Pb := by
    intro t I J
    rw [hmin, det_submatrix_mul_diagonal, map_mul, norm_mul, hsign, mul_one, ← hmin]
    exact _root_.GlobalTheory.LoopC.CovTerm.minor_pt_le τ p t I J
  have hbound := _root_.Formalism.HermitianLatticeCounting.Final.LatticeSumBounds.minorBound (r + 1) (A.map τ) (W.map τ) (B.map τ) c Pb hc hA hB hW t I J
  have hlead : ∀ l, ‖τ (_root_.Formalism.MainNotions.S.leadMinorE Z l)‖ = ‖τ (_root_.Formalism.MainNotions.S.leadMinorE P l)‖ := by
    intro l
    unfold _root_.Formalism.MainNotions.S.leadMinorE
    split_ifs with hl
    · rw [hZD', det_submatrix_mul_diagonal, map_mul, norm_mul, hsign, mul_one,
        _root_.Formalism.HermitianLatticeCounting.P.leadingMinorTriangularInvariant K (r + 1) l hl L P U (fun i => (hL i i).2 rfl) (fun i j h => (hL i j).1 h)
          (fun i => (hU i i).2 rfl) (fun i j h => (hU i j).1 h)]
    · rfl
  have hPbeq : Pb = ∏ l ∈ Finset.Icc 1 (r + 1),
      (max 1 ‖τ (_root_.Formalism.MainNotions.S.leadMinorE Z l)‖ * max 1 ‖τ (_root_.Formalism.MainNotions.S.leadMinorE Z l)‖⁻¹) := by
    rw [hPb, Finset.range_eq_Ico,
      Finset.prod_Ico_add' (fun l => _root_.GlobalTheory.LoopC.CovTerm.gg2 ‖τ (_root_.Formalism.MainNotions.S.leadMinorE P l)‖) 0 (r + 1) 1,
      zero_add, Finset.Ico_add_one_right_eq_Icc]
    refine Finset.prod_congr rfl (fun l _ => ?_)
    rw [hlead]
    rfl
  rw [← hmin, Matrix.map_mul, Matrix.map_mul, ← hPbeq]
  exact hbound
end _root_.GlobalTheory.ReducedGram
end GlobalTheory.ReducedGram
