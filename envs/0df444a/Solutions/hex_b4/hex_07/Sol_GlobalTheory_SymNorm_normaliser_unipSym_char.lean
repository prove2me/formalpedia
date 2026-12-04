-- Prove2me | solution 1 for GlobalTheory.SymNorm.normaliser_unipSym_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:00:18.576154+00:00
-- url     : https://prove2.me/submissions/19de73e7-a44c-4efb-9eb6-e85b05d9f545

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_0f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormaliserUnipSymCharPattern
import Theorems.hex_69.hex_57.Thm_GlobalTheory_SymNorm_pattern
import Theorems.hex_1d.hex_f9.Thm_GlobalTheory_SymNorm_apply_mul_inv_apply_eq_zero_of_normalizes
import Theorems.hex_d9.hex_10.Thm_GlobalTheory_SymNorm_esum_single
import Theorems.hex_b6.hex_b5.Thm_GlobalTheory_SymNorm_hC_of
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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



set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
open GlobalTheory GlobalTheory.SymNorm
variable {k : Type} [Field k] {n : ℕ}
namespace GlobalTheory.SymNorm
theorem _root_.solution : ∀ (k : Type) [Field k] (n ρ κ : ℕ), n = 2 * ρ + κ + 1 → 1 ≤ ρ → 2 ≤ κ →
    ∀ ψ : AddChar k ℂ, ψ ≠ 1 → ∀ a : Fin n → Fin n → k, (∀ i j, symEdge ρ κ i j → a i j ≠ 0) →
    ∀ M : GL (Fin n) k, (∀ h ∈ unipSym k n ρ κ, M * h * M⁻¹ ∈ unipSym k n ρ κ ∧
      ψ (edgeVal ρ κ a (M * h * M⁻¹)) = ψ (edgeVal ρ κ a h)) →
    (∀ h ∈ unipSym k n ρ κ, M⁻¹ * h * M ∈ unipSym k n ρ κ) →
    ∃ s c : kˣ, ∃ h ∈ unipSym k n ρ κ,
      (M : Matrix (Fin n) (Fin n) k) = midDiag n ρ κ (s : k) (c : k) * (h : Matrix (Fin n) (Fin n) k) := by
  intro k _ n ρ κ hn hρ hκ ψ hψ a ha M hM hM'
  have hXY : (M : Matrix (Fin n) (Fin n) k) * ((M⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hYX : ((M⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) * (M : Matrix (Fin n) (Fin n) k) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hP := apply_mul_inv_apply_eq_zero_of_normalizes M (fun h hh => (hM h hh).1)
  have hP' : ∀ p q : Fin n, Prec ρ κ p q → ∀ i j : Fin n, ¬ Prec ρ κ i j →
      ((M⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) i p * (M : Matrix (Fin n) (Fin n) k) q j = 0 := by
    have := apply_mul_inv_apply_eq_zero_of_normalizes M⁻¹ (fun h hh => by rw [inv_inv]; exact hM' h hh)
    simpa only [inv_inv] using this
  have hC := hC_of ψ hψ a M (fun h hh => (hM h hh).2)
  obtain ⟨X, hX⟩ : ∃ X, X = (M : Matrix (Fin n) (Fin n) k) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ((M⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) := ⟨_, rfl⟩
  rw [← hX, ← hY] at hXY hYX hP hP' hC
  rw [← hX]
  have patX := pattern hn hρ hκ hXY hYX hP hP'
  have patY := pattern hn hρ hκ hYX hXY hP' hP
  have diag : ∀ b : Fin n, X b b * Y b b = 1 := by
    intro b
    have h := congrFun (congrFun hXY b) b
    rw [mul_apply, Finset.sum_eq_single b, one_apply_eq] at h
    · exact h
    · intro j _ hj
      rcases eq_or_ne (X b j) 0 with h1 | h1
      · rw [h1, zero_mul]
      rcases eq_or_ne (Y j b) 0 with h2 | h2
      · rw [h2, mul_zero]
      exfalso
      have e1 := patX b j h1
      have e2 := patY j b h2
      have : j.val ≠ b.val := fun e => hj (Fin.ext e)
      unfold Prec at e1 e2; omega
    · intro h; exact absurd (Finset.mem_univ _) h
  have hX0 : ∀ b, X b b ≠ 0 := fun b => left_ne_zero_of_mul_eq_one (diag b)
  have hY0 : ∀ b, Y b b ≠ 0 := fun b => right_ne_zero_of_mul_eq_one (diag b)
  obtain ⟨tF, htF⟩ : ∃ x : Fin n, x.val = ρ + κ := ⟨⟨ρ + κ, by omega⟩, rfl⟩
  obtain ⟨tmF, htmF⟩ : ∃ x : Fin n, x.val = ρ + κ - 1 := ⟨⟨_, by omega⟩, rfl⟩
  obtain ⟨tpF, htpF⟩ : ∃ x : Fin n, x.val = ρ + κ + 1 := ⟨⟨_, by omega⟩, rfl⟩
  obtain ⟨rF, hrF⟩ : ∃ x : Fin n, x.val = ρ := ⟨⟨_, by omega⟩, rfl⟩
  obtain ⟨rmF, hrmF⟩ : ∃ x : Fin n, x.val = ρ - 1 := ⟨⟨_, by omega⟩, rfl⟩

  have S1 : X tF tmF = 0 := by
    have h := hC tmF tpF (by unfold Prec; omega)
    rw [esum_single a X Y tmF tpF tF tpF (fun i j he hne => by
      have e1 := patX i tmF (left_ne_zero_of_mul hne)
      have e2 := patY tpF j (right_ne_zero_of_mul hne)
      unfold symEdge at he; unfold Prec at e1 e2
      exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩),
      if_pos (by unfold symEdge; omega), if_neg (by unfold symEdge; omega)] at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (ha _ _ (by unfold symEdge; omega))
    · exact (mul_eq_zero.1 h).resolve_right (hY0 tpF)

  have S2 : Y rF tF = 0 := by
    have h := hC rmF rF (by unfold Prec; omega)
    rw [esum_single a X Y rmF rF rmF tF (fun i j he hne => by
      have e1 := patX i rmF (left_ne_zero_of_mul hne)
      have e2 := patY rF j (right_ne_zero_of_mul hne)
      unfold symEdge at he; unfold Prec at e1 e2
      exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩),
      if_pos (by unfold symEdge; omega), if_neg (by unfold symEdge; omega)] at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (ha _ _ (by unfold symEdge; omega))
    · exact (mul_eq_zero.1 h).resolve_left (hX0 rmF)
  have S3 : Y tF tmF = 0 := by
    have h := congrFun (congrFun hYX tF) tmF
    rw [mul_apply, Finset.sum_eq_single tmF, one_apply_ne (fun e => by rw [e] at htF; omega)] at h
    · exact (mul_eq_zero.1 h).resolve_right (hX0 tmF)
    · intro j _ hj
      rcases eq_or_ne (Y tF j) 0 with h1 | h1
      · rw [h1, zero_mul]
      rcases eq_or_ne (X j tmF) 0 with h2 | h2
      · rw [h2, mul_zero]
      exfalso
      by_cases hjt : j = tF
      · rw [hjt] at h2; exact h2 S1
      have e1 := patY tF j h1
      have e2 := patX j tmF h2
      have : j.val ≠ tmF.val := fun e => hj (Fin.ext e)
      have : j.val ≠ tF.val := fun e => hjt (Fin.ext e)
      unfold Prec at e1 e2; omega
    · intro h; exact absurd (Finset.mem_univ _) h
  have S4 : X rF tF = 0 := by
    have h := congrFun (congrFun hXY rF) tF
    rw [mul_apply, Finset.sum_eq_single tF, one_apply_ne (fun e => by rw [e] at hrF; omega)] at h
    · exact (mul_eq_zero.1 h).resolve_right (hY0 tF)
    · intro j _ hj
      rcases eq_or_ne (X rF j) 0 with h1 | h1
      · rw [h1, zero_mul]
      rcases eq_or_ne (Y j tF) 0 with h2 | h2
      · rw [h2, mul_zero]
      exfalso
      by_cases hjr : j = rF
      · rw [hjr] at h2; exact h2 S2
      have e1 := patX rF j h1
      have e2 := patY j tF h2
      have : j.val ≠ tF.val := fun e => hj (Fin.ext e)
      have : j.val ≠ rF.val := fun e => hjr (Fin.ext e)
      unfold Prec at e1 e2; omega
    · intro h; exact absurd (Finset.mem_univ _) h
  have patX' : ∀ i b : Fin n, X i b ≠ 0 → i.val = b.val ∨ Prec ρ κ i b := by
    intro i b h
    rcases patX i b h with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · exfalso; apply h
      rw [show i = rF from Fin.ext (by omega), show b = tF from Fin.ext (by omega)]; exact S4
    · exfalso; apply h
      rw [show i = tF from Fin.ext (by omega), show b = tmF from Fin.ext (by omega)]; exact S1
  have patY' : ∀ i b : Fin n, Y i b ≠ 0 → i.val = b.val ∨ Prec ρ κ i b := by
    intro i b h
    rcases patY i b h with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · exfalso; apply h
      rw [show i = rF from Fin.ext (by omega), show b = tF from Fin.ext (by omega)]; exact S2
    · exfalso; apply h
      rw [show i = tF from Fin.ext (by omega), show b = tmF from Fin.ext (by omega)]; exact S3

  have S5 : ∀ p q : Fin n, symEdge ρ κ p q → X p p = X q q := by
    intro p q he
    have hpq : Prec ρ κ p q := by unfold symEdge at he; unfold Prec; omega
    have h := hC p q hpq
    rw [esum_single a X Y p q p q (fun i j he' hne => by
      have e1 := patX' i p (left_ne_zero_of_mul hne)
      have e2 := patY' q j (right_ne_zero_of_mul hne)
      unfold symEdge at he he'; unfold Prec at e1 e2 hpq
      exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩), if_pos he, if_pos he] at h
    have h1 : X p p * Y q q = 1 := mul_left_cancel₀ (ha p q he) (by rw [mul_one]; exact h)
    exact mul_right_cancel₀ (hY0 q) (by rw [h1, diag q])
  let D : ℕ → k := fun m => if h : m < n then X ⟨m, h⟩ ⟨m, h⟩ else 0
  have hDX : ∀ i : Fin n, X i i = D i.val := fun i => by simp [D, i.2]
  have hD : ∀ m m' (hm : m < n) (hm' : m' < n),
      ((m' = m + 1 ∧ m + 1 ≠ ρ ∧ m + 1 ≠ ρ + κ) ∨ (m + 1 = ρ ∧ m' = ρ + κ)) → D m = D m' := by
    intro m m' hm hm' he
    have := S5 ⟨m, hm⟩ ⟨m', hm'⟩ he
    simpa [D, hm, hm'] using this
  have c1 : ∀ m, m < ρ → D m = D 0 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← ih (by omega)]
      exact (hD m (m + 1) (by omega) (by omega) (Or.inl ⟨rfl, by omega, by omega⟩)).symm
  have c2 : D (ρ + κ) = D 0 := by
    rw [← c1 (ρ - 1) (by omega)]
    exact (hD (ρ - 1) (ρ + κ) (by omega) (by omega) (Or.inr ⟨by omega, rfl⟩)).symm
  have c3 : ∀ m, ρ + κ + m < n → D (ρ + κ + m) = D 0 := by
    intro m hm
    induction m with
    | zero => exact c2
    | succ m ih =>
      rw [← ih (by omega)]
      exact (hD (ρ + κ + m) (ρ + κ + (m + 1)) (by omega) (by omega) (Or.inl ⟨by omega, by omega, by omega⟩)).symm
  have c4 : ∀ m, m < κ → D (ρ + m) = D ρ := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← ih (by omega)]
      exact (hD (ρ + m) (ρ + (m + 1)) (by omega) (by omega) (Or.inl ⟨by omega, by omega, by omega⟩)).symm
  have diagX : ∀ i : Fin n, X i i = if ρ ≤ i.val ∧ i.val < ρ + κ then D ρ else D 0 := by
    intro i
    rw [hDX]
    split_ifs with hi
    · have := c4 (i.val - ρ) (by omega); rwa [show ρ + (i.val - ρ) = i.val by omega] at this
    · by_cases h1 : i.val < ρ
      · exact c1 _ h1
      · have := c3 (i.val - (ρ + κ)) (by omega)
        rwa [show ρ + κ + (i.val - (ρ + κ)) = i.val by omega] at this
  have hs0 : D 0 ≠ 0 := by have := hX0 ⟨0, by omega⟩; rwa [hDX] at this
  have hc0 : D ρ ≠ 0 := by have := hX0 ⟨ρ, by omega⟩; rwa [hDX] at this
  have hDD : midDiag n ρ κ (D 0) (D ρ) * midDiag n ρ κ (D 0)⁻¹ (D ρ)⁻¹ = 1 := by
    unfold midDiag; rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; split_ifs <;> field_simp
  have hD'D : midDiag n ρ κ (D 0)⁻¹ (D ρ)⁻¹ * midDiag n ρ κ (D 0) (D ρ) = 1 := by
    unfold midDiag; rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; split_ifs <;> field_simp
  have hmd : ∀ (s c : k) (Z : Matrix (Fin n) (Fin n) k) (i j : Fin n),
      (midDiag n ρ κ s c * Z) i j = (if ρ ≤ i.val ∧ i.val < ρ + κ then c else s) * Z i j := by
    intro s c Z i j; unfold midDiag; rw [diagonal_mul]
  let U : GL (Fin n) k := ⟨midDiag n ρ κ (D 0)⁻¹ (D ρ)⁻¹ * X, Y * midDiag n ρ κ (D 0) (D ρ),
    by rw [mul_assoc, ← mul_assoc X, hXY, one_mul, hD'D],
    by rw [mul_assoc, ← mul_assoc (midDiag n ρ κ (D 0) (D ρ)), hDD, one_mul, hYX]⟩
  refine ⟨Units.mk0 (D 0) hs0, Units.mk0 (D ρ) hc0, U, ?_, ?_⟩
  · refine ⟨⟨fun i j hij => ?_, fun i => ?_⟩, fun i j h0 h1 h2 => ?_⟩
    · have hij' : j.val < i.val := hij
      show (midDiag n ρ κ (D 0)⁻¹ (D ρ)⁻¹ * X) i j = 0
      rw [hmd]
      rcases eq_or_ne (X i j) 0 with h | h
      · rw [h, mul_zero]
      · exfalso; have := patX' i j h; unfold Prec at this; omega
    · show (midDiag n ρ κ (D 0)⁻¹ (D ρ)⁻¹ * X) i i = 1
      rw [hmd, diagX]
      split_ifs with hi
      · exact inv_mul_cancel₀ hc0
      · exact inv_mul_cancel₀ hs0
    · show (midDiag n ρ κ (D 0)⁻¹ (D ρ)⁻¹ * X) i j = 0
      rw [hmd]
      rcases eq_or_ne (X i j) 0 with h | h
      · rw [h, mul_zero]
      · exfalso; have := patX' i j h; unfold Prec at this; omega
  · show X = midDiag n ρ κ (D 0) (D ρ) * (midDiag n ρ κ (D 0)⁻¹ (D ρ)⁻¹ * X)
    rw [← mul_assoc, hDD, one_mul]
end GlobalTheory.SymNorm
