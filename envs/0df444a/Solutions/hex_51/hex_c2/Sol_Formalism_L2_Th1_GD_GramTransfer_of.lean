-- Prove2me | solution 1 for Formalism.L2.Th1.GD.GramTransfer_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:22:37.847059+00:00
-- url     : https://prove2.me/submissions/87624163-5121-44a9-9b40-44f61f80a758

import Definitions.hex_e7.hex_b9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementB
import Definitions.hex_06.hex_7d.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NeZeroOfNorm
import Definitions.hex_05.hex_ac.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_QuadraticSemicharactersOfProductThetaMem
import Definitions.hex_85.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_QuasiPeriodConstUniqueOf
import Definitions.hex_06.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_MatrixFormDiagBlocksBlockEmbed
import Theorems.hex_82.hex_47.Thm_P2M_Formalism_L2_Th1_GD_GramFrameLatticeLemmas_stdH_apply__26edddcaf176
import Theorems.hex_60.hex_db.Thm_Formalism_L2_Th1_GD_GramFrameLatticeLemmas_matrixForm_diagBlocks_blockEmbed
import Theorems.hex_77.hex_e2.Thm_Formalism_L2_Th1_GD_GramFrameLatticeLemmas_smul_emb_mem
import Theorems.hex_5b.hex_6b.Thm_Formalism_L2_Th1_GD_GramFrameLatticeLemmas_eq_sum_single
import Theorems.hex_10.hex_66.Thm_Formalism_L2_Th1_GD_IotaOK_proof
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_a5.hex_83.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_le
import Theorems.hex_04.hex_ff.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_one
import Theorems.hex_b1.hex_89.Thm_Formalism_L2_Th1_E_Tor_norm_natCast
import Theorems.hex_a2.hex_3b.Thm_Formalism_L2_Th1_F_PeriodAreaSignLemmas_area_pos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom slice)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.L2.Th1.D.GaussNormEstimates (normZ_le normZ_one)
open GramFrameLatticeLemmas
namespace Formalism.L2.Th1.GD
theorem _root_.solution (hM : MulRing) (hI : IotaOK) : GramTransfer := by
  intro a b c d ha hd lam hlam hcm n _ _ h Λ g hiso p _ ι hp J _ v hv
  set L := cmL a b d ha hd lam hlam with hL
  set N := relIdx (stdLat L (Fin 4 × n)) (imgLat (g : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ))
    with hNdef
  have hd3 : d % 4 = 3 := by
    have := hcm.2.2.1
    omega
  have hNn1 : ‖(N : ℂ_[p])‖ = 1 := Formalism.L2.Th1.E.Tor.norm_natCast p hp
  have hN0 : (N : ℂ_[p]) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hNn1
    exact zero_ne_one hNn1
  have hnat : ∀ k : ℕ, ‖(k : ℂ_[p])‖ ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by simp))
  have hint : ∀ k : ℤ, ‖(k : ℂ_[p])‖ ≤ 1 := by
    intro k
    obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · simpa using hnat j
    · simpa using hnat j
  obtain ⟨Y, hY⟩ : ∃ Y : Fin 4 × J → Fin 4 × n → ℂ, ∀ x, Y x = g (emb x.1 (v x.2)) :=
    ⟨_, fun _ => rfl⟩
  have hkey : ∀ y ∈ imgLat (g : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ),
      N • y ∈ stdLat L (Fin 4 × n) := by
    intro y hy
    have h1 := AddSubgroup.nsmul_index_mem
      ((stdLat L (Fin 4 × n)).addSubgroupOf
        (imgLat (g : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ))) ⟨y, hy⟩
    rw [AddSubgroup.mem_addSubgroupOf] at h1
    simpa [hNdef, relIdx, AddSubgroup.relIndex] using h1
  have hmemimg : ∀ (x : Fin 4 × J) (ω : ℂ), ω ∈ L.lattice →
      ω • Y x ∈ imgLat (g : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ) := by
    intro x ω hω
    refine AddSubgroup.mem_map.mpr ⟨ω • emb x.1 (v x.2), smul_emb_mem (hv x.2) x.1 hω, ?_⟩
    rw [hY]
    simp [map_smul]
  have hrep : ∀ x w, ∃ m n' : ℤ, (N : ℂ) * Y x w = m + n' * omegaK d := by
    intro x w
    apply hM a b c d ha hd lam hlam hcm
    intro ω hω
    have h1 := hkey _ (hmemimg x ω hω)
    rw [stdLat, AddSubgroup.mem_pi] at h1
    have h2 := h1 w (Set.mem_univ w)
    have h3 : (N • (ω • Y x)) w = (N : ℂ) * Y x w * ω := by
      simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
      ring
    rw [h3] at h2
    exact h2
  choose M Nn hMN using hrep
  have hI := IotaOK_proof d hd3 p ι
  have hD : ∀ w x, ‖ι (Y x w)‖ ≤ 1 := by
    intro w x
    have h1 : ι (Y x w) * (N : ℂ_[p]) = ι ((M x w : ℂ) + (Nn x w : ℂ) * omegaK d) := by
      rw [← hMN, map_mul, map_natCast, mul_comm]
    have h2 := congrArg norm h1
    rw [norm_mul, hNn1, mul_one] at h2
    rw [h2]
    exact (hI.2 (M x w) (Nn x w)).1
  have hconj : ∀ y w, ι (Y y w) = ι (conj (Y y w)) +
      ι (Complex.I * ((Real.sqrt d : ℝ) : ℂ)) * (Nn y w : ℂ_[p]) / (N : ℂ_[p]) := by
    intro y w
    have h3 := (hI.2 (M y w) (Nn y w)).2
    rw [← hMN y w, map_mul ι, map_mul (starRingEnd ℂ), map_mul ι, map_natCast (starRingEnd ℂ),
      map_natCast ι] at h3
    have h4 : ι (Complex.I * ((Real.sqrt d : ℝ) : ℂ)) * (Nn y w : ℂ_[p]) / (N : ℂ_[p]) =
        ι (Y y w) - ι (conj (Y y w)) := by
      rw [div_eq_iff hN0]
      linear_combination -h3
    rw [h4]
    ring
  have harea : ((Formalism.L2.Th1.F.area L : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Formalism.L2.Th1.F.PeriodAreaSignLemmas.area_pos L).ne'
  have hgram : ∀ x y : Fin 4 × J, ∑ w, Y x w * conj (Y y w) =
      if x.1 = y.1 then hOK L h (v x.2) (v y.2) else 0 := by
    intro x y
    have h1 := hiso (emb x.1 (v x.2)) (emb y.1 (v y.2))
    rw [stdH_apply', matrixForm_diagBlocks_blockEmbed] at h1
    simp only [LinearEquiv.coe_coe] at h1
    rw [← hY x, ← hY y] at h1
    calc ∑ w, Y x w * conj (Y y w)
        = ((Formalism.L2.Th1.F.area L : ℝ) : ℂ) *
          (((Formalism.L2.Th1.F.area L : ℝ) : ℂ)⁻¹ * ∑ w, Y x w * conj (Y y w)) := by
          rw [← mul_assoc, mul_inv_cancel₀ harea, one_mul]
      _ = _ := by
          rw [h1]
          by_cases hxy : x.1 = y.1 <;> simp [hxy, hOK]
  have hsum : ∀ (z : Fin 4 × n → ℂ) (q : Fin 4 × n),
      ∑ w, g.symm (Pi.single w 1) q * z w = g.symm z q := by
    intro z q
    conv_rhs => rw [eq_sum_single z]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨fun w x => ι (Y x w),
    fun x y => ∑ w, ι (Y x w) * (Nn y w : ℂ_[p]) / (N : ℂ_[p]), ?_, ?_, ?_, ?_⟩
  · exact hD
  · intro x y
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro w _
    rw [norm_div, norm_mul, hNn1, div_one]
    exact mul_le_one₀ (hD w x) (norm_nonneg _) (hint _)
  · intro a' i b' j
    show ∑ w, ι (g.symm (Pi.single w 1) (a', i)) * ι (Y (b', j) w) = _
    simp_rw [← map_mul]
    rw [← map_sum, hsum, hY, LinearEquiv.symm_apply_apply]
    by_cases hab : a' = b' <;> simp [emb, hab]
  · intro x y
    show ∑ w, ι (Y x w) * ι (Y y w) = _
    have e1 : ∑ w, ι (Y x w) * ι (Y y w) = ∑ w, ι (Y x w * conj (Y y w)) +
        ι (Complex.I * ((Real.sqrt d : ℝ) : ℂ)) * ∑ w, ι (Y x w) * (Nn y w : ℂ_[p]) / (N : ℂ_[p]) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hconj y w, map_mul ι (Y x w)]
      ring
    rw [e1, ← map_sum, hgram x y]
    by_cases hxy : x.1 = y.1 <;> simp [hxy]
end Formalism.L2.Th1.GD
