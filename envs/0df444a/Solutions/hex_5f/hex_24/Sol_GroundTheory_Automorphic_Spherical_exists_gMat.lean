-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.exists_gMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T14:32:45.497977+00:00
-- url     : https://prove2.me/submissions/79225089-e5d7-434e-acf5-f5bb15450975

import Mathlib
import Definitions.hex_36.hex_76.Def_GroundTheory_AutomorphicForms_SphericalTriangular
import Definitions.hex_12.hex_e1.Def_GroundTheory_AutomorphicForms_SphericalMinuscule
import Theorems.hex_ec.hex_8d.Thm_GroundTheory_Automorphic_Spherical_mem_integralGL_of_forall_mem
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_cc.hex_3b.Thm_GroundTheory_Automorphic_Spherical_bdd_neg_one_iff
import Theorems.hex_59.hex_99.Thm_GroundTheory_Automorphic_Spherical_mul_mem_minusculeSet
import Theorems.hex_8d.hex_63.Thm_GroundTheory_Automorphic_Spherical_cMat_mem
import Theorems.hex_10.hex_2d.Thm_GroundTheory_Automorphic_Spherical_gMat_apply
import Theorems.hex_8b.hex_68.Thm_GroundTheory_Automorphic_Spherical_sum_lamS
import Theorems.hex_99.hex_73.Thm_GroundTheory_Automorphic_Spherical_gMat_mem_minusculeSet
import Theorems.hex_bf.hex_d1.Thm_GroundTheory_Automorphic_Spherical_bdd_one_of_mem_maximalIdeal
import Theorems.hex_ca.hex_e0.Thm_GroundTheory_Automorphic_Spherical_residueLift_sub_mem
import Theorems.hex_29.hex_ad.Thm_GroundTheory_Automorphic_Spherical_diag_mul_torusPow
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_31.hex_7f.Thm_GroundTheory_Automorphic_Iwasawa_coe_torusPow
import Theorems.hex_dd.hex_2f.Thm_GroundTheory_Automorphic_Iwasawa_exists_eq_mul_torusPow_iwasawaExponent
import Theorems.hex_2e.hex_8d.Thm_GroundTheory_Automorphic_Iwasawa_mem_unipotent_inf_integralGL_iff
import Theorems.hex_96.hex_59.Thm_GroundTheory_Automorphic_Iwasawa_torusPow_mem_borel
import Theorems.hex_d1.hex_a4.Thm_GroundTheory_Automorphic_Iwasawa_torusPow_neg
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_73.hex_1b.Thm_GroundTheory_Automorphic_Spherical_bdd_of_mem
import Theorems.hex_e5.hex_72.Thm_GroundTheory_Automorphic_Spherical_bdd_zero
import Theorems.hex_0d.hex_6f.Thm_GroundTheory_Automorphic_Spherical_bdd_zpow
import Theorems.hex_e7.hex_e6.Thm_GroundTheory_Automorphic_Spherical_le_of_bdd_zpow
import Theorems.hex_b3.hex_72.Thm_GroundTheory_Automorphic_Spherical_mem_of_bdd
import Theorems.hex_40.hex_b0.Thm_GroundTheory_Automorphic_Spherical_prod_zpow_uniformizer
import Theorems.hex_7e.hex_56.Thm_GroundTheory_Automorphic_Spherical_valuation_uniformizer_pos
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra
open ValuativeRel (valuation)
open scoped ValuativeRel
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {k : ℕ} {g : GL (Fin n) F} (hg : g ∈ minusculeSet F n k) :
    ∃ S : Finset (Fin n), S.card = k ∧ ∃ c : Pairs S → 𝓀[F],
      (QuotientGroup.mk (gMat S c) : GL (Fin n) F ⧸ integralGL F n) = QuotientGroup.mk g := by
  classical
  obtain ⟨u, hu, k₀, hk₀, he⟩ := exists_eq_mul_torusPow_iwasawaExponent F n g
  set l := iwasawaExponent F n g
  set h := u * torusPow F n l with hh
  have hhg : h = 1 * g * k₀⁻¹ := by rw [he, one_mul, mul_inv_cancel_right]
  have hM : h ∈ minusculeSet F n k := by
    rw [hhg]
    exact mul_mem_minusculeSet hg (integralGL F n).one_mem ((integralGL F n).inv_mem hk₀)
  have hmk : (QuotientGroup.mk h : GL (Fin n) F ⧸ integralGL F n) = QuotientGroup.mk g := by
    rw [hhg, one_mul]
    exact (QuotientGroup.eq.2 (by simpa using (integralGL F n).inv_mem hk₀)).symm

  have hdiag : ∀ i, (h : Matrix (Fin n) (Fin n) F) i i = π ^ l i := fun i => by
    rw [hh, diag_mul_torusPow hu, hu.2 i, one_mul]
  have hdiag_inv : ∀ i, ((h⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i i = π ^ (-l i) := by
    intro i
    have hu' : u⁻¹ ∈ unipotent F n := (unipotent F n).inv_mem hu
    rw [hh, _root_.mul_inv_rev, ← torusPow_neg, Units.val_mul, coe_torusPow, diagonal_mul,
      hu'.2 i, mul_one]
    rfl
  have hl0 : ∀ i, 0 ≤ l i := fun i => by
    have := bdd_of_mem (hM.1 i i)
    rw [hdiag] at this
    exact le_of_bdd_zpow this
  have hl1 : ∀ i, l i ≤ 1 := fun i => by
    have := bdd_neg_one_iff.2 (hM.2.1 i i)
    rw [hdiag_inv] at this
    have := le_of_bdd_zpow this
    linarith
  set S := Finset.univ.filter fun i => l i = 1
  have hlS : l = lamS S := by
    funext i
    simp only [lamS, S, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h1
    · exact h1
    · have := hl0 i
      have := hl1 i
      omega

  have hcard : S.card = k := by
    have hdet := hM.2.2
    rw [hh, Units.val_mul, det_mul, coe_torusPow, det_diagonal, prod_zpow_uniformizer,
      det_of_isUpperTriangular hu.1] at hdet
    simp only [hu.2, Finset.prod_const_one, one_mul, map_zpow₀] at hdet
    rw [← zpow_natCast] at hdet
    have hp := valuation_uniformizer_pos (F := F)
    have h1 := valuation_uniformizer_lt_one F
    have heq : ∑ i, l i = (k : ℤ) := le_antisymm
      ((zpow_le_zpow_iff_right_of_lt_one₀ hp h1).1 hdet.ge)
      ((zpow_le_zpow_iff_right_of_lt_one₀ hp h1).1 hdet.le)
    rw [hlS, sum_lamS] at heq
    exact_mod_cast heq
  refine ⟨S, hcard, ?_⟩

  set Mt : Matrix (Fin n) (Fin n) F := fun i j =>
    if i ∉ S ∧ j ∉ S then (u : Matrix (Fin n) (Fin n) F) i j else (1 : Matrix (Fin n) (Fin n) F) i j
    with hMt_def
  have hMt_row : ∀ m ∈ S, ∀ b, Mt m b = (1 : Matrix (Fin n) (Fin n) F) m b := by
    intro m hm b
    rw [hMt_def]
    exact if_neg fun h => h.1 hm
  have hMt_up : Mt.IsUpperTriangular := by
    intro i j hij
    have hij' : j < i := hij
    simp only [Mt]
    split_ifs
    · exact hu.1 hij'
    · exact Matrix.one_apply_ne (ne_of_gt hij')
  have hMt_diag : ∀ i, Mt i i = 1 := fun i => by
    simp only [Mt]
    split_ifs
    · exact hu.2 i
    · exact Matrix.one_apply_eq i
  have hMt_det : Mt.det = 1 := by
    rw [det_of_isUpperTriangular hMt_up]
    simp [hMt_diag]
  set Mg : GL (Fin n) F := ((Matrix.isUnit_iff_isUnit_det Mt).2 (by rw [hMt_det]; exact isUnit_one)).unit
  have hMg : (Mg : Matrix (Fin n) (Fin n) F) = Mt := IsUnit.unit_spec _
  have hMgK : Mg ∈ integralGL F n := by
    refine ((mem_unipotent_inf_integralGL_iff F n).2 ⟨⟨fun i j hij => ?_, fun i => ?_⟩,
      fun i j => ?_⟩).2
    · show (Mg : Matrix (Fin n) (Fin n) F) i j = 0
      rw [hMg]
      exact hMt_up hij
    · show (Mg : Matrix (Fin n) (Fin n) F) i i = 1
      rw [hMg]
      exact hMt_diag i
    · show (Mg : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F]
      rw [hMg]
      simp only [Mt]
      split_ifs with hij
      · have := hM.1 i j
        rw [hh, diag_mul_torusPow hu, hlS, lamS, if_neg hij.2, zpow_zero, mul_one] at this
        exact this
      · rw [Matrix.one_apply]
        split_ifs
        · exact (𝒪[F]).one_mem
        · exact (𝒪[F]).zero_mem
  set Y := h * Mg⁻¹ with hY
  have hYM : Y ∈ minusculeSet F n k := by
    have := mul_mem_minusculeSet hM (integralGL F n).one_mem ((integralGL F n).inv_mem hMgK)
    rwa [one_mul] at this
  have hYmk : (QuotientGroup.mk Y : GL (Fin n) F ⧸ integralGL F n) = QuotientGroup.mk h :=
    QuotientGroup.eq.2 (by
      rw [hY, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
      exact hMgK)
  have hYB : Y ∈ borel F n := (borel F n).mul_mem
    ((borel F n).mul_mem hu.1 (torusPow_mem_borel F n l)) ((borel F n).inv_mem
      ((mem_unipotent_inf_integralGL_iff F n).2 ⟨⟨fun i j hij => by
        show (Mg : Matrix (Fin n) (Fin n) F) i j = 0
        rw [hMg]
        exact hMt_up hij, fun i => by
        show (Mg : Matrix (Fin n) (Fin n) F) i i = 1
        rw [hMg]
        exact hMt_diag i⟩, fun i j => ((mem_integralGL_iff F n).1 hMgK).1 i j⟩).1.1)

  have hMinv : ∀ m j, m ∈ S → j ∉ S → ((Mg⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) m j = 0 := by
    intro m j hm hj
    have h0 : Mt * ((Mg⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) = 1 := by
      rw [← hMg, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h1 := congrFun (congrFun h0 m) j
    rw [Matrix.mul_apply, Matrix.one_apply_ne (fun h : m = j => hj (h ▸ hm))] at h1
    rw [Finset.sum_eq_single m (fun b _ hb => by rw [hMt_row m hm b, Matrix.one_apply_ne (Ne.symm hb),
      zero_mul]) (by simp), hMt_row m hm m, Matrix.one_apply_eq, one_mul] at h1
    exact h1

  have hY2 : ∀ i j, i ∉ S → j ∉ S → (Y : Matrix (Fin n) (Fin n) F) i j =
      (1 : Matrix (Fin n) (Fin n) F) i j := by
    intro i j hi hj
    have h0 : Mt * ((Mg⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) = 1 := by
      rw [← hMg, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h1 := congrFun (congrFun h0 i) j
    rw [← h1, hY, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : m ∈ S
    · rw [hMinv m j hm hj, mul_zero, mul_zero]
    · congr 1
      rw [hh, diag_mul_torusPow hu, hlS, lamS, if_neg hm, zpow_zero, mul_one]
      simp only [Mt, hi, hm, not_false_eq_true, and_self, if_true]

  set c : Pairs S → 𝓀[F] := fun p => IsLocalRing.residue 𝒪[F]
    ⟨(Y : Matrix (Fin n) (Fin n) F) p.1.1 p.1.2, hYM.1 _ _⟩
  refine ⟨c, ?_⟩
  rw [← hmk, ← hYmk]
  refine (QuotientGroup.eq.2 ?_).symm

  set P : Matrix (Fin n) (Fin n) F := diagonal fun j => if j ∉ S then 1 else 0
  set Dm : Matrix (Fin n) (Fin n) F := (gMat S c : Matrix (Fin n) (Fin n) F) - (Y : Matrix _ _ F) * P
    with hDm_def
  have hDm : MBdd F 1 Dm := by
    intro l' j
    simp only [Dm, Matrix.sub_apply, mul_diagonal, P]
    rw [gMat_apply]
    by_cases hj : j ∈ S
    · have hlj : lamS S j = 1 := if_pos hj
      simp only [hj, not_true_eq_false, if_false, mul_zero, sub_zero, hlj]
      have hδ : (1 : Matrix (Fin n) (Fin n) F) l' j + cMat S c l' j ∈ 𝒪[F] := by
        refine Subring.add_mem _ ?_ (cMat_mem c l' j)
        rw [Matrix.one_apply]
        split_ifs
        · exact (𝒪[F]).one_mem
        · exact (𝒪[F]).zero_mem
      simpa using (bdd_of_mem hδ).mul (bdd_zpow (F := F) 1)
    · have hlj : lamS S j = 0 := if_neg hj
      simp only [hj, not_false_eq_true, if_true, mul_one, hlj, zpow_zero]
      by_cases hl : l' ∈ S
      · rcases lt_or_gt_of_ne (show l' ≠ j from fun h => hj (h ▸ hl)) with hlt | hgt
        · have hp : l' ∈ S ∧ j ∉ S ∧ l' < j := ⟨hl, hj, hlt⟩
          rw [Matrix.one_apply_ne (ne_of_lt hlt), zero_add]
          simp only [cMat, dif_pos hp, c]
          exact bdd_one_of_mem_maximalIdeal (residueLift_sub_mem _)
        · rw [Matrix.one_apply_ne (ne_of_gt hgt), zero_add,
            cMat_apply_of_not c (fun h => absurd h.2.2 (not_lt.2 hgt.le)), hYB hgt, sub_zero]
          exact bdd_zero 1
      · rw [cMat_apply_of_not c (fun h => hl h.1), add_zero, hY2 l' j hl hj, sub_self]
        exact bdd_zero 1
  have hZ : (((Y⁻¹ : GL (Fin n) F) * gMat S c : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      P + ((Y⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) * Dm := by
    have hYY : ((Y⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) * (Y : Matrix (Fin n) (Fin n) F) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [Units.val_mul, hDm_def, Matrix.mul_sub, ← Matrix.mul_assoc, hYY, Matrix.one_mul]
    abel
  refine mem_integralGL_of_forall_mem (fun i j => ?_) ?_
  · rw [hZ, Matrix.add_apply]
    refine Subring.add_mem _ ?_ (mem_of_bdd ?_)
    · simp only [P, diagonal_apply]
      split_ifs
      all_goals first | exact (𝒪[F]).one_mem | exact (𝒪[F]).zero_mem
    · have := MBdd.mul (A := ((Y⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F))
        (fun a b => bdd_neg_one_iff.2 (hYM.2.1 a b)) hDm i j
      simpa using this
  · rw [Units.val_mul, det_mul, map_mul]
    have h1 := hYM.2.2
    have h2 := (gMat_mem_minusculeSet S c).2.2
    rw [hcard] at h2
    have h3 : valuation F ((Y⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det *
        valuation F (Y : Matrix (Fin n) (Fin n) F).det = 1 := by
      rw [← map_mul, ← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one, map_one]
    rw [h2, ← h1, h3]
end GroundTheory.Automorphic.Spherical
