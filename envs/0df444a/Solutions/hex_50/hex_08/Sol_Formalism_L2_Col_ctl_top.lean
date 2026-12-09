-- Prove2me | solution 1 for Formalism.L2.Col.ctl_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T18:41:23.469808+00:00
-- url     : https://prove2.me/submissions/dc48e76b-c9cc-4b5b-8322-48e61c3404e7

import Definitions.hex_77.hex_01.Def_Formalism_LocalToGlobal_Columns_ChainTopLaw
import Definitions.hex_b6.hex_9f.Def_Formalism_LocalToGlobal_Columns_ReferenceKernelEquivOfLastComponent
import Definitions.hex_b1.hex_66.Def_Formalism_LocalToGlobal_Columns_ChainTopLawB
import Theorems.hex_56.hex_c9.Thm_Formalism_L2_Col_ctl_unitV_ne
import Theorems.hex_c5.hex_81.Thm_Formalism_L2_Col_ctl_unitV_inv_mul
import Theorems.hex_8f.hex_c7.Thm_Formalism_L2_Col_ctl_lamJsym_lamJ
import Theorems.hex_ef.hex_db.Thm_Formalism_ELL_FormalGroupPointsSubgroup_sub_le
import Theorems.hex_49.hex_fd.Thm_Formalism_ELL_FormalGroupPointsTorsion_sub_le
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_37.hex_3c.Thm_Formalism_L2_Col_ciMem_stdAt
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_7a.hex_86.Thm_Formalism_L2_Col_ciSingle_mem
import Theorems.hex_d0.hex_97.Thm_Formalism_L2_Col_ctl_TL_mem
import Theorems.hex_30.hex_29.Thm_Formalism_L2_Col_ctl_congr
import Theorems.hex_19.hex_e2.Thm_Formalism_L2_Col_ctl_det_TL
import Theorems.hex_c3.hex_36.Thm_Formalism_L2_Col_ctl_det_red
import Theorems.hex_53.hex_95.Thm_Formalism_L2_Col_ctl_fixCol_zero
import Theorems.hex_8f.hex_40.Thm_Formalism_L2_Col_ctl_lamGBS_lamJ
import Theorems.hex_76.hex_fe.Thm_Formalism_L2_Col_ctl_lamJ_TL
import Theorems.hex_eb.hex_81.Thm_Formalism_L2_Col_ctl_mem_JGsym
import Theorems.hex_11.hex_fa.Thm_Formalism_L2_Col_ctl_tgt
import Theorems.hex_5b.hex_3f.Thm_Formalism_L2_Col_ocbS_atN_of_lt
import Theorems.hex_c3.hex_75.Thm_Formalism_L2_Col_ocbS_eN_single
import Theorems.hex_fd.hex_1c.Thm_Formalism_L2_Col_xt_map_std
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hlaw : CtlPhiLaw) (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) {K : Type} [Field K]
    (σ₀ : K →+* ℂ) (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) {k₀ rS r t m n' N c' : ℕ}
    (hc' : c' = 0) (hr0 : r = k₀ + 2 * rS + 1) (hm : 2 ≤ m) (ht : 0 < t) (hn' : n' = r + (m - 1) * t) (hN : N = r + m * t + 1)
    (hrn' : r ≤ n') (hrN : r ≤ N)
    {κ : Sp E n' ≃ₗ[E] Sp E n'} (hκ : κ ∈ GLint E n' P) {H : GL (Fin n') (𝓞 E ⧸ P.asIdeal)}
    (hH : H ∈ HJsym (𝓞 E ⧸ P.asIdeal) n' k₀ r t (m - 1) rS hrn')
    (hred : ∀ x ∈ stdAt E n' P, redV P (κ x) = (H⁻¹).1.mulVec (redV P x))
    {κ' : Sp E N ≃ₗ[E] Sp E N} (hκ' : κ' ∈ GLint E N P) {H' : GL (Fin N) (𝓞 E ⧸ P.asIdeal)}
    (hH' : H' ∈ HXmsym (𝓞 E ⧸ P.asIdeal) N k₀ r t m rS hrN)
    (hred' : ∀ x ∈ stdAt E N P, redV P (κ' x) = (H'⁻¹).1.mulVec (redV P x))
    (y : HomE E n' N) (hy : ∀ j l, IntAt P (y (Pi.single j 1) l)) :
    LocE.unitV (χ (m - 1)) (LinearEquiv.det κ : E) * LocE.unitV (χ (m - 1))⁻¹ (LinearEquiv.det κ' : E) *
        LocE.PhiGS (P := P) q ψ₀ χ k₀ rS r t m c' n' 0 (N - 1)
          (prXpG E N ∘ₗ (κ'.symm.toLinearMap ∘ₗ y ∘ₗ κ.toLinearMap) ∘ₗ LinearMap.funLeft E E (Fin.castAdd c')) =
      ((lamXmsym ψ₀ χ N k₀ r t m rS hrN ⟨H', hH'⟩ : Kˣ) : K) * ((lamJsym ψ₀ χ n' k₀ r t (m - 1) rS hrn' ⟨H, hH⟩ : Kˣ) : K)⁻¹ *
        LocE.PhiGS (P := P) q ψ₀ χ k₀ rS r t m c' n' 0 (N - 1) (prXpG E N ∘ₗ y ∘ₗ LinearMap.funLeft E E (Fin.castAdd c')) := by
  subst hc' hr0
  have hq0 := ciQ_ne_zero hu
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have hN' : N' = k₀ + 2 * rS + 1 + m * t := by omega
  have hinv' : H'⁻¹ ∈ HXmsym (𝓞 E ⧸ P.asIdeal) (N' + 1) k₀ (k₀ + 2 * rS + 1) t m rS hrN := Subgroup.inv_mem _ hH'
  have hA : ∀ p : Fin N', (H' : Matrix (Fin (N' + 1)) (Fin (N' + 1)) (𝓞 E ⧸ P.asIdeal)) (Fin.castSucc p) (Fin.last N') = 0 :=
    ctl_fixCol_zero hH'.2 hN'
  have hA' : ∀ p : Fin N', ((H'⁻¹ : GL (Fin (N' + 1)) (𝓞 E ⧸ P.asIdeal)) : Matrix (Fin (N' + 1)) (Fin (N' + 1)) (𝓞 E ⧸ P.asIdeal))
      (Fin.castSucc p) (Fin.last N') = 0 := ctl_fixCol_zero hinv'.2 hN'
  have hll' : ((H'⁻¹ : GL (Fin (N' + 1)) (𝓞 E ⧸ P.asIdeal)) : Matrix (Fin (N' + 1)) (Fin (N' + 1)) (𝓞 E ⧸ P.asIdeal))
      (Fin.last N') (Fin.last N') = 1 := by
    rw [hinv'.2 (Fin.last N') (Fin.last N') (by rw [Fin.val_last]; exact hN'), Matrix.one_apply_eq]
  obtain ⟨γ, hγ, hγJ, hγr, hgA, hgl⟩ := ctl_tgt (q := q) hq hu hN' hrN (by omega) (by omega) (by omega) ht hκ' hH'.1 hA hA' hred'
  let γ' : Sp E (N' + 1 - 1) ≃ₗ[E] Sp E (N' + 1 - 1) := γ
  have hκJ : κ ∈ LocE.JGsym P q k₀ rS (k₀ + 2 * rS + 1) t n' 0 :=
    ctl_mem_JGsym hq hu (by omega) (by omega) hrn' ht (by omega) hκ (Subgroup.inv_mem _ hH) hred
  have hY : ∀ l s, l < N' + 1 → s < n' → IntAt P (Loc.atN (y (κ (Loc.eN E n' s))) l) := by
    intro l s hl hs
    have hv : κ (Loc.eN E n' s) ∈ stdAt E n' P := (hκ _).2 (by rw [ocbS_eN_single hs]; exact ciSingle_mem _)
    have h1 := xt_map_std y hy hv
    rw [ocbS_atN_of_lt _ hl]
    exact (ciMem_stdAt P _).1 h1 _
  have hcongr := ctl_congr hq hu ψ₀ χ (k₀ := k₀) (rS := rS) (r := k₀ + 2 * rS + 1) (t := t) (j := m) (n' := n') (N := N' + 1)
    (by omega) (by omega) (by omega) (by have : (m - 1) * t ≤ m * t := Nat.mul_le_mul_right t (Nat.sub_le m 1); omega)
    κ'.symm.toLinearMap γ'.symm.toLinearMap y κ.toLinearMap hgA hgl hY
  have hL := hlaw E K P q ψ₀ χ k₀ rS t m n' (N' + 1 - 1) hq hu (by omega) ht (by omega) (by omega) γ' κ hγJ hκJ
    (prXpG E (N' + 1) ∘ₗ y ∘ₗ LinearMap.funLeft E E (Fin.castAdd 0))
  rw [hcongr, hL]

  letI := resField P
  have hinvJ : ((lamJsym ψ₀ χ n' k₀ (k₀ + 2 * rS + 1) t (m - 1) rS hrn' ⟨H⁻¹, Subgroup.inv_mem _ hH⟩ : Kˣ) : K) =
      ((lamJsym ψ₀ χ n' k₀ (k₀ + 2 * rS + 1) t (m - 1) rS hrn' ⟨H, hH⟩ : Kˣ) : K)⁻¹ := by
    rw [show (⟨H⁻¹, Subgroup.inv_mem _ hH⟩ : ↥(HJsym (𝓞 E ⧸ P.asIdeal) n' k₀ (k₀ + 2 * rS + 1) t (m - 1) rS hrn')) = ⟨H, hH⟩⁻¹ from rfl,
      map_inv, Units.val_inv_eq_inv_val]
  have hκL : LocE.lamGBS q ψ₀ χ k₀ (k₀ + 2 * rS + 1) t (m - 1) n' 0 κ.toLinearMap =
      ((lamJsym ψ₀ χ n' k₀ (k₀ + 2 * rS + 1) t (m - 1) rS hrn' ⟨H, hH⟩ : Kˣ) : K)⁻¹ := by
    rw [← hinvJ]
    apply σ₀.injective
    rw [ctl_lamGBS_lamJ (RingEquiv.refl (𝓞 E ⧸ P.asIdeal)) σ₀ ψ₀ χ (by omega) (by omega) hκ hred,
      ctl_lamJsym_lamJ σ₀ ψ₀ χ ht (by omega) hrn']
  set A := ctlTLGL H' hA hA' with hAdef
  have hAmem : A ∈ HJsym (𝓞 E ⧸ P.asIdeal) N' k₀ (k₀ + 2 * rS + 1) t m rS (by omega) := ctl_TL_mem hrN (by omega) hH'.1 hA hA'
  have hXm : ((lamXmsym ψ₀ χ (N' + 1) k₀ (k₀ + 2 * rS + 1) t m rS hrN ⟨H', hH'⟩ : Kˣ) : K) =
      ((lamJsym ψ₀ χ N' k₀ (k₀ + 2 * rS + 1) t m rS (by omega) ⟨A, hAmem⟩ : Kˣ) : K) := by
    apply σ₀.injective
    have e1 : ((lamXmsym ψ₀ χ (N' + 1) k₀ (k₀ + 2 * rS + 1) t m rS hrN ⟨H', hH'⟩ : Kˣ) : K) =
        ((lamJsym ψ₀ χ (N' + 1) k₀ (k₀ + 2 * rS + 1) t m rS hrN ⟨H', hH'.1⟩ : Kˣ) : K) := rfl
    rw [e1, ctl_lamJsym_lamJ σ₀ ψ₀ χ ht (by omega) hrN, ctl_lamJsym_lamJ σ₀ ψ₀ χ ht (by omega) (by omega),
      ctl_lamJ_TL _ _ (by omega) (by omega)]
    rfl
  have hγL : (LocE.lamGBS q ψ₀ χ k₀ (k₀ + 2 * rS + 1) t m (N' + 1 - 1) 0 γ'.toLinearMap)⁻¹ =
      ((lamXmsym ψ₀ χ (N' + 1) k₀ (k₀ + 2 * rS + 1) t m rS hrN ⟨H', hH'⟩ : Kˣ) : K) := by
    have h1 : LocE.lamGBS q ψ₀ χ k₀ (k₀ + 2 * rS + 1) t m (N' + 1 - 1) 0 γ'.toLinearMap =
        ((lamJsym ψ₀ χ N' k₀ (k₀ + 2 * rS + 1) t m rS (by omega) ⟨A⁻¹, Subgroup.inv_mem _ hAmem⟩ : Kˣ) : K) := by
      apply σ₀.injective
      rw [ctl_lamJsym_lamJ σ₀ ψ₀ χ ht (by omega) (by omega)]
      exact ctl_lamGBS_lamJ (RingEquiv.refl (𝓞 E ⧸ P.asIdeal)) σ₀ ψ₀ χ (k₀ := k₀) (r := k₀ + 2 * rS + 1) (t := t) (j := m)
        (n := N') (by omega) (by omega) hγ hγr
    rw [h1, hXm, show (⟨A⁻¹, Subgroup.inv_mem _ hAmem⟩ : ↥(HJsym (𝓞 E ⧸ P.asIdeal) N' k₀ (k₀ + 2 * rS + 1) t m rS (by omega))) =
      ⟨A, hAmem⟩⁻¹ from rfl, map_inv, Units.val_inv_eq_inv_val, inv_inv]

  have hHu : IsUnit ((H⁻¹ : GL (Fin n') (𝓞 E ⧸ P.asIdeal)) : Matrix (Fin n') (Fin n') (𝓞 E ⧸ P.asIdeal)).det :=
    isUnit_iff_exists_inv.2 ⟨(H : Matrix (Fin n') (Fin n') (𝓞 E ⧸ P.asIdeal)).det, by
      rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]⟩
  have hdκ := ctl_det_red hκ hred
  have huS : LocE.unitV (χ (m - 1)) (LinearEquiv.det κ : E) ≠ 0 := ctl_unitV_ne _ (by rw [hdκ.2]; exact hHu)
  have hdκ' := ctl_det_red hκ' hred'
  have hdγ := ctl_det_red hγ hγr
  have hH'u : IsUnit ((H'⁻¹ : GL (Fin (N' + 1)) (𝓞 E ⧸ P.asIdeal)) : Matrix (Fin (N' + 1)) (Fin (N' + 1)) (𝓞 E ⧸ P.asIdeal)).det :=
    isUnit_iff_exists_inv.2 ⟨(H' : Matrix (Fin (N' + 1)) (Fin (N' + 1)) (𝓞 E ⧸ P.asIdeal)).det, by
      rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]⟩
  have hab : redP P (LinearEquiv.det κ' : E) = redP P (LinearEquiv.det γ' : E) := by
    rw [hdκ'.2]
    show _ = redP P (LinearEquiv.det γ : E)
    rw [hdγ.2, ctl_det_TL _ hA' hll']
    rfl
  have hTγ : LocE.unitV (χ (m - 1))⁻¹ (LinearEquiv.det κ' : E) * LocE.unitV (χ (m - 1)) (LinearEquiv.det γ' : E) = 1 :=
    ctl_unitV_inv_mul (χ (m - 1)) hab (by rw [hdκ'.2]; exact hH'u)
  rw [hκL, hγL]
  calc LocE.unitV (χ (m - 1)) (LinearEquiv.det κ : E) * LocE.unitV (χ (m - 1))⁻¹ (LinearEquiv.det κ' : E) *
        (((lamJsym ψ₀ χ n' k₀ (k₀ + 2 * rS + 1) t (m - 1) rS hrn' ⟨H, hH⟩ : Kˣ) : K)⁻¹ *
          (LocE.unitV (χ (m - 1)) (LinearEquiv.det κ : E))⁻¹ *
          ((lamXmsym ψ₀ χ (N' + 1) k₀ (k₀ + 2 * rS + 1) t m rS hrN ⟨H', hH'⟩ : Kˣ) : K) *
          LocE.unitV (χ (m - 1)) (LinearEquiv.det γ' : E) *
          LocE.PhiGS (P := P) q ψ₀ χ k₀ rS (k₀ + 2 * rS + 1) t m 0 n' 0 (N' + 1 - 1)
            (prXpG E (N' + 1) ∘ₗ y ∘ₗ LinearMap.funLeft E E (Fin.castAdd 0)))
      = (LocE.unitV (χ (m - 1)) (LinearEquiv.det κ : E) * (LocE.unitV (χ (m - 1)) (LinearEquiv.det κ : E))⁻¹) *
          (LocE.unitV (χ (m - 1))⁻¹ (LinearEquiv.det κ' : E) * LocE.unitV (χ (m - 1)) (LinearEquiv.det γ' : E)) *
          (((lamXmsym ψ₀ χ (N' + 1) k₀ (k₀ + 2 * rS + 1) t m rS hrN ⟨H', hH'⟩ : Kˣ) : K) *
            ((lamJsym ψ₀ χ n' k₀ (k₀ + 2 * rS + 1) t (m - 1) rS hrn' ⟨H, hH⟩ : Kˣ) : K)⁻¹ *
            LocE.PhiGS (P := P) q ψ₀ χ k₀ rS (k₀ + 2 * rS + 1) t m 0 n' 0 (N' + 1 - 1)
              (prXpG E (N' + 1) ∘ₗ y ∘ₗ LinearMap.funLeft E E (Fin.castAdd 0))) := by ring
    _ = _ := by rw [mul_inv_cancel₀ huS, hTγ, one_mul, one_mul]
end Formalism.L2.Col
