-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.posInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:29:26.870131+00:00
-- url     : https://prove2.me/submissions/0a416973-4357-4ba7-b0df-1b4e94d9c54c

import Definitions.hex_93.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_IsMultiHom
import Definitions.hex_42.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DgFalseDiag
import Theorems.hex_dc.hex_cd.Thm_Formalism_MainNotions_TestSideCounting_Nv_eq
import Theorems.hex_a7.hex_b2.Thm_Formalism_MainNotions_TestSideCounting_fam_deg
import Theorems.hex_71.hex_02.Thm_Formalism_MainNotions_TestSideCounting_key_inj
import Theorems.hex_c0.hex_df.Thm_Formalism_L2_G_Model_Nv_false_eq
import Theorems.hex_ed.hex_e4.Thm_Formalism_L2_G_Model_Nv_true_eq
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
open Formalism.L2.G.Model (Nv Nv_true_eq Nv_false_eq)
open scoped MonomialOrder
private theorem linearIndependent_of_degree_injective {σ ι F : Type} [Field F] (M : MonomialOrder σ) (v : ι → MvPolynomial σ F)
    (hv : ∀ i, v i ≠ 0) (hinj : Function.Injective fun i => M.degree (v i)) : LinearIndependent F v := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hne
  have hne' : (s.filter fun j => g j ≠ 0).Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hne⟩⟩
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image (s.filter fun j => g j ≠ 0)
    (fun j => M.toSyn (M.degree (v j))) hne'
  rw [Finset.mem_filter] at hi0
  have hc := congrArg (MvPolynomial.coeff (M.degree (v i0))) hg
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single i0] at hc
  · rw [MvPolynomial.coeff_smul, smul_eq_mul] at hc
    have hlc : MvPolynomial.coeff (M.degree (v i0)) (v i0) ≠ 0 := M.leadingCoeff_ne_zero_iff.mpr (hv i0)
    exact mul_ne_zero hi0.2 hlc hc
  · intro j hj hji0
    rw [MvPolynomial.coeff_smul, smul_eq_mul]
    by_cases hgj : g j = 0
    · rw [hgj, zero_mul]
    · have hle := hmax j (Finset.mem_filter.mpr ⟨hj, hgj⟩)
      have hlt : M.toSyn (M.degree (v j)) < M.toSyn (M.degree (v i0)) := by
        refine lt_of_le_of_ne hle ?_
        intro heq
        exact hji0 (hinj (M.toSyn.injective heq))
      rw [M.coeff_eq_zero_of_lt hlt, mul_zero]
  · intro h
    exact absurd hi0.1 h
private theorem exists_ne_zero_prod_Nv_pow_eq_smul_prod_Mv (F : Type) [Field F] (m : ℕ) (vec : Bool) (α : Fin (m + 1) →₀ ℕ) :
    ∃ u : F, u ≠ 0 ∧ ∏ c, Nv F m vec c ^ α c = u • ∏ c, Mv F m vec c ^ α c := by
  refine ⟨∏ c, ((sg F m vec c : Fˣ) : F) ^ α c, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr (fun c _ => pow_ne_zero _ (Units.ne_zero _))
  · rw [smul_eq_C_mul, map_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro c _
    rw [Nv_eq, Units.smul_def, smul_eq_C_mul, mul_pow, map_pow]
end Formalism.MainNotions.TestSideCounting
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
open Formalism.L2.G.Model (Nv Nv_true_eq Nv_false_eq)
open scoped MonomialOrder
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution : PosInd := by
  unfold PosInd
  intro F _ m _ top vec d ν htop _ b hb
  have hdeg : ∀ y : {α : Fin (m + 1) →₀ ℕ // ∑ c, α c = d} × Xs m top vec ν,
      (colLex (m + 1) (m + 1)).degree ((∏ c, Nv F m vec c ^ y.1.1 c) * b y.2) =
          (∑ c, y.1.1 c • dg m vec c) + y.2.1 ∧
        (∏ c, Nv F m vec c ^ y.1.1 c) * b y.2 ≠ 0 := by
    intro y
    obtain ⟨u, hu, he⟩ := exists_ne_zero_prod_Nv_pow_eq_smul_prod_Mv F m vec y.1.1
    obtain ⟨h1, h2⟩ := fam_deg F m vec y.1.1 (b y.2) y.2.1 (hb y.2)
    have hne : (∏ c, Mv F m vec c ^ y.1.1 c) * b y.2 ≠ 0 := by
      intro h0
      rw [h0, MonomialOrder.leadingCoeff_zero] at h2
      exact zero_ne_one h2
    rw [he, smul_mul_assoc]
    refine ⟨?_, smul_ne_zero hu hne⟩
    rw [MonomialOrder.degree_smul_of_isRegular (isRegular_of_ne_zero hu), h1]
  apply linearIndependent_of_degree_injective (colLex (m + 1) (m + 1))
  · intro y
    exact (hdeg y).2
  · intro y y' hyy
    have e : (∑ c, y.1.1 c • dg m vec c) + y.2.1 = (∑ c, y'.1.1 c • dg m vec c) + y'.2.1 := by
      rw [← (hdeg y).1, ← (hdeg y').1]
      exact hyy
    have hα := key_inj m top vec d ν htop y.1.1 y'.1.1 y.1.2 y'.1.2 y.2 y'.2 e
    have h2 : y.2.1 = y'.2.1 := by
      rw [hα] at e
      exact add_left_cancel e
    exact Prod.ext (Subtype.ext hα) (Subtype.ext h2)
end Formalism.MainNotions.TestSideCounting
