-- Prove2me | solution 1 for GlobalTheory.ZH.TestSpan.norm_mul_le_of_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:39:18.084589+00:00
-- url     : https://prove2.me/submissions/eec48e4c-c04d-4071-ad4f-3a4ab48ddc54

import Mathlib
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AddHomExtSingle
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_28.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormMulLeOfIrreducible
import Theorems.hex_6c.hex_be.Thm_GlobalTheory_ZH_TestSpan_norm_sum_lt
import Theorems.hex_ff.hex_d5.Thm_P2M_GlobalTheory_ZH_TestSpan_map_mulVec__efd9b229be03
import Theorems.hex_06.hex_f8.Thm_GlobalTheory_ZH_mem_OO_iff
import Theorems.hex_97.hex_36.Thm_GlobalTheory_ZH_not_isUnit_OO_iff
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TestSpan
variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J]
namespace GlobalTheory.ZH.TestSpan
theorem _root_.solution {I : Type} (P : Matrix J J (OO p)) (hP : P * P = P) (s : Set I)
    (A : I → Matrix J J (OO p)) (hcomm : ∀ h ∈ s, P * A h = A h * P)
    (hirr : ∀ W : Submodule (kb p) (J → kb p),
      (∀ v ∈ W, (P.map (IsLocalRing.residue (OO p))).mulVec v = v) →
      (∀ h ∈ s, ∀ v ∈ W, ((A h).map (IsLocalRing.residue (OO p))).mulVec v ∈ W) →
      W = ⊥ ∨ ∀ v, (P.map (IsLocalRing.residue (OO p))).mulVec v = v → v ∈ W)
    (M : Submodule (OO p) (J → PadicAlgCl p))
    (hM : ∀ h ∈ s, ∀ e ∈ M, ((A h).map (OO p).subtype).mulVec e ∈ M)
    (x : J → PadicAlgCl p) (δ ε : ℝ) (hε : 0 < ε) (hx : ∀ e ∈ M, ‖e ⬝ᵥ x‖ ≤ δ)
    (hle : ∀ i, ‖∑ j, (P j i : PadicAlgCl p) * x j‖ ≤ ε) (i₁ : J) (hge : ε ≤ ‖∑ j, (P j i₁ : PadicAlgCl p) * x j‖)
    (v : J → PadicAlgCl p) (hv : v ∈ M) (hPv : (P.map (OO p).subtype).mulVec v = v) (j : J) :
    ‖v j‖ * ε ≤ δ := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖) ⟨j, Finset.mem_univ _⟩
  refine (mul_le_mul_of_nonneg_right (hi₀ j (Finset.mem_univ _)) hε.le).trans ?_
  by_cases h0 : v i₀ = 0
  · simpa [h0] using hx 0 M.zero_mem
  have hpos : 0 < ‖v i₀‖ := norm_pos_iff.2 h0
  let r := IsLocalRing.residue (OO p)
  let W : Submodule (kb p) (J → kb p) :=
    { carrier := {z | ∃ w : J → OO p, P.mulVec w = w ∧ v i₀ • (fun j => (w j : PadicAlgCl p)) ∈ M ∧
        z = fun j => r (w j)}
      add_mem' := by
        rintro _ _ ⟨w, h1, h2, rfl⟩ ⟨w', h1', h2', rfl⟩
        refine ⟨w + w', by rw [Matrix.mulVec_add, h1, h1'], ?_, funext fun j => by simp⟩
        convert M.add_mem h2 h2' using 1
        funext j
        simp [mul_add]
      zero_mem' := ⟨0, by simp, by
        convert M.zero_mem using 1
        funext j
        simp, funext fun j => by simp⟩
      smul_mem' := by
        rintro c _ ⟨w, h1, h2, rfl⟩
        obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
        refine ⟨a • w, by rw [Matrix.mulVec_smul, h1], ?_, funext fun j => by simp [r]⟩
        convert M.smul_mem a h2 using 1
        funext j
        change v i₀ * ((a : PadicAlgCl p) * w j) = (a : PadicAlgCl p) * (v i₀ * w j)
        ring }
  have hW := hirr W (by
      rintro _ ⟨w, h1, -, rfl⟩
      rw [map_mulVec', h1])
    (by
      rintro h hh _ ⟨w, h1, h2, rfl⟩
      refine ⟨(A h).mulVec w, ?_, ?_, map_mulVec' _ _ _⟩
      · rw [Matrix.mulVec_mulVec, hcomm h hh, ← Matrix.mulVec_mulVec, h1]
      · have h3 := hM h hh _ h2
        rw [Matrix.mulVec_smul] at h3
        have h4 := map_mulVec' (OO p).subtype (A h) w
        simp only [ValuationSubring.coe_subtype] at h4 h3
        rwa [h4] at h3)
  let w₀ : J → OO p := fun j => ⟨v j / v i₀, (mem_OO_iff _).2 (by
    rw [norm_div, div_le_one hpos]
    exact hi₀ j (Finset.mem_univ _))⟩
  have hw₀ : v i₀ • (fun j => (w₀ j : PadicAlgCl p)) = v := by
    funext j
    change v i₀ * (v j / v i₀) = v j
    field_simp
  have hmem : (fun j => r (w₀ j)) ∈ W := by
    refine ⟨w₀, ?_, hw₀.symm ▸ hv, rfl⟩
    have h4 := map_mulVec' (OO p).subtype P w₀
    simp only [ValuationSubring.coe_subtype] at h4 hPv
    rw [← hw₀, Matrix.mulVec_smul, h4] at hPv
    funext j
    exact Subtype.ext (mul_left_cancel₀ h0 (congrFun hPv j))
  rcases hW with hW | hW
  · rw [hW, Submodule.mem_bot] at hmem
    have h1 : w₀ i₀ = 1 := Subtype.ext (div_self h0)
    have h2 := congrFun hmem i₀
    simp [h1] at h2
  have hcol : P.mulVec (fun j => P j i₁) = fun j => P j i₁ := by
    funext j
    exact congrFun (congrFun hP j) i₁
  obtain ⟨w, h1, h2, h3⟩ := hW (fun j => r (P j i₁)) (by rw [map_mulVec', hcol])
  have hz : ∀ j, ‖((P j i₁ - w j : OO p) : PadicAlgCl p)‖ < 1 := fun j => by
    rw [← not_isUnit_OO_iff, ← IsLocalRing.residue_ne_zero_iff_isUnit, not_not, map_sub]
    exact sub_eq_zero.2 (congrFun h3 j)
  have hfix : ∀ j, (P j i₁ - w j : OO p) = ∑ i, P j i * (P i i₁ - w i) := fun j => by
    have h5 := congrFun hcol j
    have h6 := congrFun h1 j
    simp only [Matrix.mulVec, dotProduct] at h5 h6
    simp only [mul_sub, Finset.sum_sub_distrib, h5, h6]
  have hsum : ∑ j, ((P j i₁ - w j : OO p) : PadicAlgCl p) * x j =
      ∑ i, ((P i i₁ - w i : OO p) : PadicAlgCl p) * ∑ j, (P j i : PadicAlgCl p) * x j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hfix j, AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MulMemClass.coe_mul]
    ring
  have hlt : ‖∑ j, ((P j i₁ - w j : OO p) : PadicAlgCl p) * x j‖ < ε := by
    rw [hsum]
    refine norm_sum_lt _ hε fun i => ?_
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hle i) (norm_nonneg _)).trans_lt (by nlinarith [hz i])
  have hdec : ∑ j, (P j i₁ : PadicAlgCl p) * x j =
      ∑ j, ((P j i₁ - w j : OO p) : PadicAlgCl p) * x j + ∑ j, (w j : PadicAlgCl p) * x j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  have hw : ε ≤ ‖∑ j, (w j : PadicAlgCl p) * x j‖ := by
    rw [hdec] at hge
    have := hge.trans (IsUltrametricDist.norm_add_le_max _ _)
    rcases le_max_iff.1 this with h | h
    · exact absurd h (not_le.2 hlt)
    · exact h
  have h7 := hx _ h2
  rw [smul_dotProduct, smul_eq_mul, norm_mul] at h7
  exact (mul_le_mul_of_nonneg_left hw hpos.le).trans h7
end GlobalTheory.ZH.TestSpan
