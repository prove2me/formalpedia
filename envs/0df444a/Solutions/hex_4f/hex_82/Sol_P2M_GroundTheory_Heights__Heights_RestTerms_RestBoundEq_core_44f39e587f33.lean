-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_RestTerms_RestBoundEq_core_44f39e587f33
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:43:31.033361+00:00
-- url     : https://prove2.me/submissions/83da7b91-999e-4e9b-81bb-cb9a8381eadc

import Mathlib
import Definitions.hex_be.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_DegPolynomialIsHomogeneous
import Definitions.hex_3e.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_FlagIntegralRealTransferOfSyzygy
import Definitions.hex_a5.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_StaircaseIsHomogeneous
import Definitions.hex_51.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_RestAt
import Theorems.hex_7d.hex_25.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CoinvAtTop_proof_7264ddd9e7c0
import Theorems.hex_c8.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CoinvIdealComponent_proof_f098e93102bb
import Theorems.hex_b4.hex_68.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CoinvIdealRepresentation_proof_04cfae8b11db
import Theorems.hex_97.hex_70.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CoinvMonomialReduction_proof_77102dd9ef11
import Theorems.hex_98.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CoinvPolynomialReduction_proof_3ff9742bbded
import Theorems.hex_40.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CoinvStaircaseComponent_proof_f0c640dde185
import Theorems.hex_42.hex_92.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CoinvStaircaseDegree_proof_96f3a35ebb69
import Theorems.hex_21.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CoinvStepReduction_proof_a8ba17646d54
import Theorems.hex_70.hex_39.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_DividedDifferenceOfVandermonde_intersectionNumber_baseChange_f96b4ef5e673
import Theorems.hex_99.hex_45.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FibreTranslationInvariance_intersectionNumber_baseChange_3d6d70b6bd77
import Theorems.hex_c4.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagEq_stairConst_pos_222c1b8e74d9
import Theorems.hex_56.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagIntegralProportional_intersectionNumber_baseChange_171f006c2d43
import Theorems.hex_bf.hex_81.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_HomogeneousComponentMul_proof_071fefd82e0b
import Theorems.hex_00.hex_89.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_RestBoundEq_degPolynomial_isHomogeneous_6d40f6c1a032
import Theorems.hex_2f.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_RestBoundEq_flagIntegralReal_transfer_of_syzygy_46d401452df6
import Theorems.hex_ba.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_RestBoundEq_le_dimFl_f78b9b4583b1
import Theorems.hex_01.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_RestBoundEq_lieClass_reduce_e2c9fec1dea1
import Theorems.hex_25.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_RestBoundEq_lieSign_cases_f1c7f4a12339
import Theorems.hex_dc.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_RestBoundEq_smallPowerSum_isHomogeneous_2a132a7b9e5e
import Theorems.hex_bd.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_RestBoundEq_syzygy_term_zero_de0130de93cd
import Theorems.hex_3b.hex_49.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_RestPolynomialHomogeneous_proof_f2df7f9e3d50
import Theorems.hex_f1.hex_20.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_ShiftTotalValues_intersectionNumber_baseChange_cec9bc5bd23f
import Theorems.hex_5a.hex_26.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_TermBoundEq_flagIntegralReal_rootRingToReal_7e4d0bc52d89
import Theorems.hex_e3.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_VandermondeOfHomogeneous_proof_eb784eab83eb
import Theorems.hex_4a.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_flagIntegralReal_eq_mul_ddConst_cd95a7f5162d
import Theorems.hex_e8.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_isPowerSumDecomposition_homogeneousComponent_1cfac9be02a7
import Theorems.hex_34.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_C_43a59c7a9997
import Theorems.hex_37.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_X_6be993a34174
import Theorems.hex_05.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_isHomogeneous_iff_1053195a886d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_C_43a59c7a9997
attribute [local simp] P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_X_6be993a34174



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.RestTerms
open MvPolynomial Finset
noncomputable section
open GroundTheory.Heights₂.Heights.RestTerms.RestBoundEq
namespace GroundTheory.Heights₂.Heights.RestTerms.RestBoundEq
theorem _root_.solution (hA : RestBound.Statement)
    (f r a j k : ℕ) (c : SmallBlock) (bot : Bool) (h : r + a = j + k)
    (hf : 1 ≤ f) (hr : 1 ≤ r) (ha : 1 ≤ a) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hsp : ∀ m τ, rootRingToReal f (r + a) j k h (smallPowerSum f r a c m τ) =
      IndefiniteRowSideFullHecke.RestTerms.smallPsum f j k bot m τ)
    (hF : rootRingToReal f (r + a) j k h (restPolynomial f r a c) = IndefiniteRowSideFullHecke.RestTerms.restPoly f j k bot)
    (hD : rootRingToReal f (r + a) j k h (smallBlockMu f r a c ^ (f * (r * a)) * fibreClass f r a c) =
      IndefiniteRowSideFullHecke.RestTerms.degPoly f j k bot)
    (hn : f * (r * a) = IndefiniteRowSideFullHecke.RestTerms.nDim f j k)
    (I : IndefiniteRowSideFullHecke.RestTerms.Roots f j k →ₗ[ℝ] ℝ) (hI : IndefiniteRowSideFullHecke.RestTerms.IsFlagIntegral f j k I)
    (vol : ℝ) (hvol : 0 < vol) (P : Set ℕ) (B₀ : ℝ)
    (hB₀ : 4 * f * ((j + k : ℕ) : ℝ) ^ 2 ≤ B₀)
    (σ : ℕ → ℕ → Fin f → Fin f × Bool) (Q : Fin f → ℕ → IndefiniteRowSideFullHecke.RestTerms.Roots f j k)
    (hQ : IndefiniteRowSideFullHecke.RestTerms.IsPsumDecomp f j k (IndefiniteRowSideFullHecke.RestTerms.restPoly f j k bot) Q) :
    Summable (fun p : IndefiniteRowSideFullHecke.RestTerms.primesOver P B₀ =>
        IndefiniteRowSideFullHecke.RestTerms.restAt f j k I vol σ Q p.1) ∧
      |∑' p : IndefiniteRowSideFullHecke.RestTerms.primesOver P B₀, IndefiniteRowSideFullHecke.RestTerms.restAt f j k I vol σ Q p.1| ≤
        1.6 * ((IndefiniteRowSideFullHecke.RestTerms.nDim f j k : ℝ) + 1) * vol *
          |I (IndefiniteRowSideFullHecke.RestTerms.degPoly f j k bot)| := by
  have hB₀' : 4 * (f : ℝ) * ((r + a : ℕ) : ℝ) ^ 2 ≤ B₀ := by rw [h]; exact hB₀
  obtain ⟨⟨Q₀, hQ₀⟩, hall⟩ := hA f r a c B₀ hf hr ha hB₀'
  have hFh := RestPolynomialHomogeneous.proof VandermondeOfHomogeneous.proof f r a c
  obtain ⟨hQh, -⟩ := isPowerSumDecomposition_homogeneousComponent f (r + a) _ Q₀ hFh hQ₀
  set Qh : ℕ → Fin f → RootRing f (r + a) :=
    fun m τ => homogeneousComponent (topDegree f (r + a) + 1 - m) (Q₀ m τ) with hQhdef
  obtain ⟨c₀, -, hIc⟩ := FlagIntegralProportional.intersectionNumber_baseChange f j k hf hj hk I hI
  set κ : ℝ := c₀ / FlagEq.stairConst f (j + k) with hκ
  have hIκ : ∀ G : IndefiniteRowSideFullHecke.RestTerms.Roots f j k, G.IsHomogeneous (IndefiniteRowSideFullHecke.RestTerms.dimFl f j k) →
      I G = κ * flagIntegralReal f (j + k) G := by
    intro G hG
    rw [hIc G hG, flagIntegralReal_eq_mul_ddConst, hκ]
    field_simp [FlagEq.stairConst_pos.ne']
  have htop : topDegree f (r + a) = IndefiniteRowSideFullHecke.RestTerms.dimFl f j k := by
    rw [h]; rfl
  have hDle := le_dimFl f j k hf
  set s : ℕ → ℕ → Fin f → Fin f := fun p n τ => (σ p n τ).1 with hs
  set e : ℕ → ℕ → Fin f → ℕ → ℚ := fun p n τ m => lieSign bot (σ p n τ).2 (m - 1) with he
  obtain ⟨hsum, hbd⟩ := hall Qh hQh s e (fun _ _ _ _ => lieSign_cases _ _ _) P
  have hQ' : IndefiniteRowSideFullHecke.RestTerms.IsPsumDecomp f j k (rootRingToReal f (r + a) j k h (restPolynomial f r a c))
      Q := by rw [hF]; exact hQ
  have hterm : ∀ (p : ℕ) (τ : Fin f) (m : ℕ), m ∈ Icc 2 (j + k) → ∀ n : ℕ,
      IndefiniteRowSideFullHecke.RestTerms.restTerm f j k I σ Q p τ m n =
        κ * (((p : ℝ) ^ ((n + 1) * m))⁻¹ * ((e p (n + 1) τ m *
          restTerm f (r + a) Qh m τ (smallPowerSum f r a c (m - 1) (s p (n + 1) τ)) : ℚ) : ℝ)) := by
    intro p τ m hm n
    obtain ⟨hm2, hmN⟩ := Finset.mem_Icc.1 hm
    have hlie := lieClass_reduce f j k hf bot I hI Q hQ.1 (σ p (n + 1) τ) τ m hm2 hmN
    have hG := smallPowerSum_isHomogeneous f r a c (m - 1) (σ p (n + 1) τ).1
    have hhom : (IndefiniteRowSideFullHecke.RestTerms.smallPsum f j k bot (m - 1) (σ p (n + 1) τ).1 * Q τ m).IsHomogeneous
        (IndefiniteRowSideFullHecke.RestTerms.dimFl f j k) := by
      rw [← hsp]
      have := ((rootRingToReal_isHomogeneous_iff f (r + a) j k h _ _).2 hG).mul
        (hQ.1 τ m (by omega) hmN)
      convert this using 1
      omega
    have hwd := flagIntegralReal_transfer_of_syzygy f (r + a) j k h _ Qh hQh Q hQ'.2 m τ _
      (fun S hS => syzygy_term_zero hA f r a c hf hr ha S hS τ (σ p (n + 1) τ).1 m hm2 (by omega))
    rw [IndefiniteRowSideFullHecke.RestTerms.restTerm, hlie, hIκ _ hhom, ← hsp, hwd]
    simp only [restTerm, he, hs]
    push_cast
    ring
  have hIcc : Finset.Icc 2 (r + a) = Finset.Icc 2 (j + k) := by rw [h]
  have hmodel : ∀ p : ℕ, IndefiniteRowSideFullHecke.RestTerms.restAt f j k I vol σ Q p =
      vol * κ * restPrimeModel f r a c Qh s e p := by
    intro p
    have hX : (∑ τ : Fin f, ∑ m ∈ Icc 2 (j + k), ∑' n : ℕ,
        IndefiniteRowSideFullHecke.RestTerms.restTerm f j k I σ Q p τ m n) =
        κ * ∑ τ : Fin f, ∑ m ∈ Icc 2 (r + a), ∑' n : ℕ, ((p : ℝ) ^ ((n + 1) * m))⁻¹ *
          ((e p (n + 1) τ m * restTerm f (r + a) Qh m τ
            (smallPowerSum f r a c (m - 1) (s p (n + 1) τ)) : ℚ) : ℝ) := by
      rw [hIcc, Finset.mul_sum]
      refine sum_congr rfl fun τ _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun m hm => ?_
      rw [← tsum_mul_left]
      exact tsum_congr fun n => hterm p τ m hm n
    rw [IndefiniteRowSideFullHecke.RestTerms.restAt, restPrimeModel, hX]
    ring
  have hs' : Summable (fun p : {p : ℕ // p ∈ P ∧ p.Prime ∧ B₀ < p} =>
      restPrimeModel f r a c Qh s e p) := summable_abs_iff.1 hsum
  have hJ : I (IndefiniteRowSideFullHecke.RestTerms.degPoly f j k bot) = κ * (fibreDegree f r a c : ℝ) := by
    have hh : (IndefiniteRowSideFullHecke.RestTerms.degPoly f j k bot).IsHomogeneous (IndefiniteRowSideFullHecke.RestTerms.dimFl f j k) := by
      rw [← hD, ← htop]
      exact (rootRingToReal_isHomogeneous_iff f (r + a) j k h _ _).2 (degPolynomial_isHomogeneous f r a c)
    rw [hIκ _ hh, ← hD, TermBoundEq.flagIntegralReal_rootRingToReal]
    rfl
  have hn' : ((f * (r * a) + 1 : ℕ) : ℝ) = (IndefiniteRowSideFullHecke.RestTerms.nDim f j k : ℝ) + 1 := by
    rw [hn]; push_cast; ring
  rw [hn'] at hbd
  refine ⟨?_, ?_⟩
  · show Summable (fun p : {p : ℕ // p ∈ P ∧ p.Prime ∧ B₀ < p} =>
      IndefiniteRowSideFullHecke.RestTerms.restAt f j k I vol σ Q p.1)
    simp_rw [hmodel]
    exact hs'.mul_left _
  · show |∑' p : {p : ℕ // p ∈ P ∧ p.Prime ∧ B₀ < p}, IndefiniteRowSideFullHecke.RestTerms.restAt f j k I vol σ Q p.1| ≤ _
    simp_rw [hmodel]
    rw [tsum_mul_left, abs_mul, abs_mul, abs_of_pos hvol, hJ, abs_mul]
    have h0 : 0 ≤ vol * |κ| := by positivity
    calc vol * |κ| * |∑' p : {p : ℕ // p ∈ P ∧ p.Prime ∧ B₀ < p}, restPrimeModel f r a c Qh s e p|
        ≤ vol * |κ| * (1.6 * ((IndefiniteRowSideFullHecke.RestTerms.nDim f j k : ℝ) + 1) * |(fibreDegree f r a c : ℝ)|) :=
          mul_le_mul_of_nonneg_left hbd h0
      _ = _ := by ring
end GroundTheory.Heights₂.Heights.RestTerms.RestBoundEq
