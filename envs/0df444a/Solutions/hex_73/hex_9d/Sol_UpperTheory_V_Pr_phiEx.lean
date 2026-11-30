-- Prove2me | solution 1 for UpperTheory.V.Pr.phiEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:55:50.870926+00:00
-- url     : https://prove2.me/submissions/5e0a1451-b5a2-4c2b-9135-e566803183e0

import Definitions.hex_8c.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SecondThirdPrimeConditionTransferAlt
import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Definitions.hex_8f.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_UnipTorsion
import Definitions.hex_9b.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_CoB
import Definitions.hex_ba.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_DetMem
import Definitions.hex_c0.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_TraceMem
import Definitions.hex_e5.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_MemPowSmulLe
import Definitions.hex_21.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_CharpolyFlag
import Definitions.hex_f4.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Imports
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_0e.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_ExistsAdjoinCoeffCharacterSubMemMaximalIdealPow
import Definitions.hex_22.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_PxIsCont
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_07.hex_72.Thm_UpperTheory_V_CA_d_gmap
import Theorems.hex_ba.hex_ce.Thm_UpperTheory_V_CA_exists_adjoin_coeff_character_sub_mem_maximalIdeal_pow
import Theorems.hex_46.hex_8d.Thm_UpperTheory_V_Fr_B_gen
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_84.hex_5c.Thm_UpperTheory_V_Fr_det_mem
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
set_option linter.overlappingInstances false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr UpperTheory.V
section Gen
variable {n : ℕ} {A G : Type} [CommRing A] [Group G]
private theorem px_coef {O : Type} [CommRing O] [Algebra O A] (B : Subalgebra O A) (M : Matrix (Fin n) (Fin n) A)
    (c : A) (hc : c ∈ B)
    (h : ∀ α, MvPolynomial.coeff α (∑ a : Fin 2, (MvPolynomial.X a : MvPolynomial (Fin 2) A) •
      (![1, M] a).map (MvPolynomial.C : A →+* MvPolynomial (Fin 2) A)).det ∈ B) (i : ℕ) : (c • M).charpoly.coeff i ∈ B := by
  let φ : MvPolynomial (Fin 2) A →ₐ[A] Polynomial A := MvPolynomial.aeval ![Polynomial.X, -Polynomial.C c]
  have h1 : φ (∑ a : Fin 2, (MvPolynomial.X a : MvPolynomial (Fin 2) A) • (![1, M] a).map (MvPolynomial.C : A →+* MvPolynomial (Fin 2) A)).det =
      (c • M).charpoly := by
    rw [AlgHom.map_det]
    unfold Matrix.charpoly
    congr 1
    ext i j : 2
    by_cases h : i = j <;> simp [φ, Fin.sum_univ_two, Matrix.charmatrix_apply, h, Matrix.one_apply, sub_eq_add_neg]
  generalize (∑ a : Fin 2, (MvPolynomial.X a : MvPolynomial (Fin 2) A) • (![1, M] a).map (MvPolynomial.C : A →+* MvPolynomial (Fin 2) A)).det = P at h h1
  have h2 : φ P ∈ Polynomial.liftsRing (B.val : B →+* A) := by
    rw [P.as_sum, map_sum]
    refine sum_mem fun α _ => ?_
    rw [MvPolynomial.aeval_monomial]
    refine mul_mem ⟨Polynomial.C ⟨_, h α⟩, by simp⟩ (prod_mem fun a _ => pow_mem ?_ _)
    fin_cases a
    · exact ⟨Polynomial.X, by simp⟩
    · exact ⟨-Polynomial.C ⟨c, hc⟩, by simp⟩
  obtain ⟨q, hq⟩ := h2
  rw [← h1, ← hq]
  simp
end Gen
section Tw
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O]
  {F : Frame l (ResidueField O)} {n : ℕ} {G : W.GFrame l} {r : W.Resid G O n} (K : Pr.TwLink F r)
  {A : Type} [CommRing A] [Algebra O A]
variable [IsCO O A]
end Tw
end

set_option autoImplicit false
set_option linter.overlappingInstances false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr UpperTheory.V
namespace UpperTheory.V.Pr
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [UpperTheory.V.Fr.IsCoef l O] [Algebra ℤ_[l] O] (F : UpperTheory.V.Fr.Frame l (IsLocalRing.ResidueField O)) (n : ℕ) (T : UpperTheory.V.Pr.Setup F n), T.PhiEx := by
  intro l _ O _ _ _ _ _ F n T
  haveI : IsNoetherianRing O := PrincipalIdealRing.isNoetherianRing
  have hn : n ≠ 0 := by have := T.n23; omega
  obtain ⟨f, hf, -⟩ := T.B.univ T.S.R (px_pair T.K hn T.S.lift)
  replace hf : T.B.u.Maps (f : T.B.B →+* T.S.R) (W.GDet.ofRep (T.K.tw T.S.ρ)) (T.K.twψ T.S.ρ) := hf
  have hlam : ∀ i g, f (T.B.u.D.lam i (MonoidAlgebra.single g 1)) =
      (W.GDet.ofRep (T.K.tw T.S.ρ)).lam i (MonoidAlgebra.single g 1) := fun i g => by
    have := ((CA.d_gmap T.B.u.D).2.2.1 (f : T.B.B →+* T.S.R) (MonoidAlgebra.single g 1)).2 i
    rw [MonoidAlgebra.mapRingHom_single, map_one, hf.1] at this
    exact this.symm
  have hψ : ∀ v i g, f (T.B.u.ψ v i g) =
      (T.S.ρ.ψ (T.K.e v) i (T.K.lam v g) : T.S.R) * algebraMap O T.S.R (T.K.κ (T.G.φ v g)) :=
    fun v i g => congrArg Units.val (DFunLike.congr_fun (hf.2 v i) g)
  have hmem : ∀ x, f x ∈ T.S.B := fun x N => by
    obtain ⟨y, hy, hxy⟩ := CA.exists_adjoin_coeff_character_sub_mem_maximalIdeal_pow T.r T.B N x
    have h1 : f y ∈ T.S.B := by
      refine (Algebra.adjoin_le (S := T.S.B.comap f) ?_) hy
      rintro a (⟨i, g, -, -, rfl⟩ | ⟨v, i, g, rfl⟩)
      · show f _ ∈ T.S.B
        rw [hlam, W.GDet.lam, px_chi, MonoidAlgebra.lift_single, one_smul]
        refine mul_mem (pow_mem (neg_mem (one_mem _)) _) ?_
        refine px_coef T.S.B (T.S.ρ.r (T.K.π g)) _ (T.S.B.algebraMap_mem (T.K.κ g : O)) (fun α => ?_) _
        have h2 := det_mem T.ok T.n23 T.S 2 ![1, T.K.π g] α
        have h3 : ∀ a : Fin 2, T.S.ρ.r (![1, T.K.π g] a) = ![1, T.S.ρ.r (T.K.π g)] a := fun a => by
          fin_cases a
          · exact map_one T.S.ρ.r
          · rfl
        simp only [h3] at h2
        exact h2
      · show f _ ∈ T.S.B
        rw [hψ]
        exact mul_mem (T.S.ψ_mem _ _ _) (T.S.B.algebraMap_mem _)
    obtain ⟨z, hz, hyz⟩ := h1 N
    refine ⟨z, hz, ?_⟩
    have hle : maximalIdeal T.B.B ^ N ≤ (maximalIdeal T.S.R ^ N).comap (f : T.B.B →+* T.S.R) := by
      refine le_trans (Ideal.pow_right_mono (fun y hy => ?_) N) (Ideal.le_comap_pow _ N)
      show f y ∈ maximalIdeal T.S.R
      rw [← res_eq_zero_iff O, res_map, res_eq_zero_iff]
      exact hy
    have h3 : f (x - y) ∈ maximalIdeal T.S.R ^ N := hle hxy
    rw [map_sub] at h3
    simpa using add_mem h3 hyz
  have hun : ∀ (u : Oˣ) (x : T.S.R), x * algebraMap O T.S.R u ∈ f.range → x ∈ f.range := fun u x hx => by
    have := mul_mem hx (f.range.algebraMap_mem ((u⁻¹ : Oˣ) : O))
    rwa [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one] at this
  have hle : T.S.B ≤ f.range := by
    refine B_gen T.ok T.n23 T.S T.B.B f (fun g => ?_) fun v i g => ?_
    · obtain ⟨g, rfl⟩ := T.K.π_surj g
      refine hun (T.K.κ g) _ ⟨T.B.u.D.lam 1 (MonoidAlgebra.single g 1), (hlam 1 g).trans ?_⟩
      rw [← W.GDet.tr, px_tr hn, MonoidAlgebra.lift_single, one_smul, mul_comm]
      exact trace_smul _ _
    · obtain ⟨v, rfl⟩ := T.K.e.surjective v
      obtain ⟨g, rfl⟩ := (T.K.lam v).surjective g
      exact hun _ _ ⟨_, hψ v i g⟩
  refine ⟨f.codRestrict T.S.B hmem, hf, fun y => ?_⟩
  obtain ⟨x, hx⟩ := hle y.2
  exact ⟨x, Subtype.ext hx⟩
end UpperTheory.V.Pr
