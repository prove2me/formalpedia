-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.factBlock
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:36:29.308643+00:00
-- url     : https://prove2.me/submissions/19defc08-49b2-4b3e-941c-9c5f45f30f17

import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
import Definitions.hex_96.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwMemIwC
import Definitions.hex_22.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwFactTorus
import Definitions.hex_d3.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwFactBlock
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_af.hex_15.Thm_GlobalTheory_RootEx_Model_conj_mem
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_9c.hex_67.Thm_GlobalTheory_SmGL_val_diagT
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
import Theorems.hex_47.hex_12.Thm_UpperTheory_V_AlgebraTools_dom_one
import Theorems.hex_3a.hex_b3.Thm_UpperTheory_V_AlgebraTools_pm_apply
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
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
noncomputable section
namespace UpperTheory.V.AlgebraTools.FactBlock
section Blocks
variable {R : Type} [CommRing R] {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α]
  [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)] [Fintype n] [DecidableEq n]
end Blocks
section Loc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
  {C : Subgroup 𝓀[k]ˣ}
private theorem conj_entry (σ : Equiv.Perm (Fin n)) (s : Fin n → kˣ) (g : GL (Fin n) k) (a c : Fin n) :
    (diagT k (Fin n) s * pm k n σ⁻¹ * g * (diagT k (Fin n) s * pm k n σ⁻¹)⁻¹).val a c =
      (s a : k) * g.val (σ a) (σ c) * ((s c : k))⁻¹ := by
  have h1 : (pm k n σ⁻¹ * g * pm k n σ).val a c = g.val (σ a) (σ c) := by
    simp only [Units.val_mul, Matrix.mul_apply, pm_apply, Equiv.Perm.eq_inv_iff_eq]
    simp [eq_comm (a := σ a)]
  have h2 : diagT k (Fin n) s * pm k n σ⁻¹ * g * (diagT k (Fin n) s * pm k n σ⁻¹)⁻¹ =
      diagT k (Fin n) s * (pm k n σ⁻¹ * g * pm k n σ) * diagT k (Fin n) s⁻¹ := by
    simp only [map_inv]
    group
  rw [h2, Units.val_mul, Units.val_mul, val_diagT, val_diagT, mul_diagonal, diagonal_mul, h1]
  simp
private theorem conj_mem (S : Subgroup (GL (Fin n) k)) (σ : Equiv.Perm (Fin n)) (s : Fin n → kˣ)
    (h : ∀ g ∈ S ⊓ iwC k n C, ∀ a c, a ≠ c →
      valuation k ((s a : k) * g.val (σ a) (σ c) * ((s c : k))⁻¹) ≤ 1 ∧
      (c < a → valuation k ((s a : k) * g.val (σ a) (σ c) * ((s c : k))⁻¹) < 1))
    {x : GL (Fin n) k} (hx : x = diagT k (Fin n) s * pm k n σ⁻¹) :
    ∀ g ∈ S ⊓ iwC k n C, x * g * x⁻¹ ∈ iwC k n C := by
  subst hx
  have key : ∀ g ∈ S ⊓ iwC k n C,
      Good C (diagT k (Fin n) s * pm k n σ⁻¹ * g * (diagT k (Fin n) s * pm k n σ⁻¹)⁻¹).val := by
    intro g hg
    have hd : ∀ a, (s a : k) * g.val (σ a) (σ a) * ((s a : k))⁻¹ = g.val (σ a) (σ a) := fun a => by
      field_simp
    obtain ⟨h1, h2, h3⟩ := good_of_mem hg.2
    refine ⟨fun a c => ?_, fun a c hc => ?_, fun a => ?_⟩
    · rw [conj_entry]
      by_cases hac : a = c
      · subst hac
        rw [hd]
        exact h1 _ _
      · exact (h g hg a c hac).1
    · rw [conj_entry]
      exact (h g hg a c hc.ne').2 hc
    · rw [conj_entry, hd]
      exact h3 _
  intro g hg
  refine mem_of_good (key g hg) ?_
  have := key g⁻¹ (inv_mem hg)
  convert this using 2
  group
omit [TopologicalSpace k] [IsNonarchimedeanLocalField k] in
private theorem val_le {x z : kˣ} (h : valuation k (x : k) ≤ valuation k (z : k)) (y : k) :
    valuation k ((x : k) * y * (z : k)⁻¹) ≤ valuation k y := by
  have hz : 0 < valuation k (z : k) := zero_lt_iff.2 (by simp)
  rw [map_mul, map_mul, map_inv₀, mul_inv_le_iff₀ hz, mul_comm]
  exact mul_le_mul_right h _
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] in
private theorem pm_diag (σ : Equiv.Perm (Fin n)) (t : Fin n → kˣ) :
    pm k n σ * diagT k (Fin n) t = diagT k (Fin n) (fun a => t (σ⁻¹ a)) * pm k n σ := by
  ext a c
  rw [Units.val_mul, Units.val_mul, val_diagT, val_diagT, mul_diagonal, diagonal_mul, pm_apply]
  split_ifs with h
  · subst h
    simp
  · simp
private theorem unif_val {x : kˣ} (hx : IsUnif x) :
    valuation k (x : k) < 1 ∧ ∀ y : k, valuation k y < 1 → valuation k y ≤ valuation k (x : k) := by
  obtain ⟨p, hp, h⟩ := hx
  have key : ∀ x : 𝒪[k], ¬ IsUnit x ↔ valuation k (algebraMap 𝒪[k] k x) < 1 := by
    intro x
    rw [(Valuation.integer.integers (valuation k)).isUnit_iff_valuation_eq_one]
    exact ⟨fun h => lt_of_le_of_ne x.2 h, fun h => h.ne⟩
  refine ⟨h ▸ (key p).1 hp.not_isUnit, fun y hy => ?_⟩
  let y' : 𝒪[k] := ⟨y, hy.le⟩
  have h1 : y' ∈ IsLocalRing.maximalIdeal 𝒪[k] := (key y').2 hy
  rw [hp.maximalIdeal_eq, Ideal.mem_span_singleton] at h1
  rw [← h]
  exact (Valuation.integer.integers (valuation k)).le_of_dvd h1
end Loc
section Main
variable {n : ℕ} (i j : Fin n)
variable {i j}
private theorem block_swap₂ (a : Fin n) : bl i j (Equiv.swap i j a) = bl i j a := by
  unfold bl
  rw [Equiv.swap_apply_def]
  split_ifs <;> simp_all
private theorem block_ne_iff (h : (j : ℕ) = i + 1) {a c : Fin n} :
    bl i j a ≠ bl i j c ↔ a ≠ c ∧ ¬ (a = i ∧ c = j) ∧ ¬ (a = j ∧ c = i) := by
  unfold bl
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  (C : Subgroup 𝓀[k]ˣ)
private theorem mem_Mf (h : (j : ℕ) = i + 1) (g : GL (Fin n) k) :
    g ∈ (FF C h).Mf ↔ ∀ a c, bl i j a ≠ bl i j c → g.val a c = 0 := by
  constructor
  · rintro ⟨h1, h2⟩ a c hac
    rcases lt_or_gt_of_ne hac with h' | h'
    · exact (mem_parab (e := opp (ee i j))).1 h2 a c h'
    · exact mem_parab.1 h1 a c h'
  · intro h1
    exact ⟨mem_parab.2 fun a c hac => h1 a c (ne_of_gt hac),
      (mem_parab (e := opp (ee i j))).2 fun a c hac => h1 a c (ne_of_lt hac)⟩
private theorem pos_mono (h : (j : ℕ) = i + 1) (σ : Equiv.Perm (Fin n)) (hσ : σ⁻¹ = σ)
    (hb : ∀ a, bl i j (σ a) = bl i j a) (t : Fin n → kˣ) (ht : Dom t) :
    (FF C h).Pos (pm k n σ * diagT k (Fin n) t) := by
  refine ⟨(mem_Mf C h _).2 fun a c hac => ?_, ?_, ?_⟩
  · rw [Units.val_mul, val_diagT, mul_diagonal, pm_apply, if_neg, zero_mul]
    rintro rfl
    exact hac (hb c)
  · refine conj_mem _ σ (fun a => t (σ a)) (fun g hg a c hac => ?_) (by rw [pm_diag, hσ])
    by_cases hlt : bl i j (σ a) < bl i j (σ c)
    · refine ⟨(val_le (ht _ _ (lt_of_block_lt h hlt).le) _).trans ((good_of_mem hg.2).1 _ _), fun hc => ?_⟩
      rw [hb, hb] at hlt
      exact absurd (lt_of_block_lt h hlt) hc.not_gt
    · rw [mem_unipRad' hg.1 _ _ hlt, one_apply_ne (σ.injective.ne hac)]
      simp
  · have := conj_mem (C := C) (FF C h).Lf σ t⁻¹ (fun g hg a c hac => ?_)
      (x := (pm k n σ * diagT k (Fin n) t)⁻¹) (by simp only [map_inv]; group)
    · simpa only [inv_inv] using this
    by_cases hlt : bl i j (σ c) < bl i j (σ a)
    · have h1 := (good_of_mem hg.2).2.1 _ _ (lt_of_block_lt h hlt)
      rw [hb, hb] at hlt
      have h2 : valuation k ((t⁻¹ a : kˣ) : k) ≤ valuation k ((t⁻¹ c : kˣ) : k) := by
        simp only [Pi.inv_apply, Units.val_inv_eq_inv_val, map_inv₀]
        exact inv_anti₀ (zero_lt_iff.2 (by simp)) (ht _ _ (lt_of_block_lt h hlt).le)
      have h3 := (val_le h2 (g.val (σ a) (σ c))).trans_lt h1
      exact ⟨h3.le, fun _ => h3⟩
    · rw [mem_unipRad' (e := opp (ee i j)) hg.1 _ _ hlt, one_apply_ne (σ.injective.ne hac)]
      simp
private theorem conj_diag (h : (j : ℕ) = i + 1) (s : Fin n → kˣ)
    (hs : valuation k (s i : k) = valuation k (s j : k)) :
    ∀ g ∈ (FF C h).Mf ⊓ iwC k n C, diagT k (Fin n) s * g * (diagT k (Fin n) s)⁻¹ ∈ iwC k n C := by
  refine conj_mem _ 1 s (fun g hg a c hac => ?_) (by simp)
  by_cases hb : bl i j a = bl i j c
  · have h1 : valuation k (s a : k) ≤ valuation k (s c : k) := by
      by_cases h2 : a = i ∧ c = j
      · rw [h2.1, h2.2, hs]
      · by_cases h3 : a = j ∧ c = i
        · rw [h3.1, h3.2, hs]
        · exact absurd hb ((block_ne_iff h).2 ⟨hac, h2, h3⟩)
    exact ⟨(val_le h1 _).trans ((good_of_mem hg.2).1 _ _),
      fun hc => (val_le h1 _).trans_lt ((good_of_mem hg.2).2.1 _ _ hc)⟩
  · simp only [Equiv.Perm.coe_one, id]
    rw [(mem_Mf C h g).1 hg.1 a c hb]
    simp
private theorem conj_swap (h : (j : ℕ) = i + 1) {x : kˣ} (hx : IsUnif x) (s : Fin n → kˣ) (hs : s j = s i * x) :
    ∀ g ∈ (FF C h).Mf ⊓ iwC k n C, (diagT k (Fin n) s * pm k n (Equiv.swap i j)) * g *
      (diagT k (Fin n) s * pm k n (Equiv.swap i j))⁻¹ ∈ iwC k n C := by
  have hij : i < j := by rw [Fin.lt_def]; omega
  obtain ⟨hx1, hx2⟩ := unif_val hx
  have hx0 : 0 < valuation k (x : k) := zero_lt_iff.2 (by simp)
  refine conj_mem _ (Equiv.swap i j) s (fun g hg a c hac => ?_) (by simp)
  obtain ⟨g1, g2, -⟩ := good_of_mem hg.2
  by_cases h2 : a = i ∧ c = j
  · obtain ⟨rfl, rfl⟩ := h2
    refine ⟨?_, fun hc => absurd hij hc.not_gt⟩
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right, hs]
    have : (s a : k) * g.val c a * (((s a * x : kˣ) : k))⁻¹ = g.val c a * (x : k)⁻¹ := by
      rw [Units.val_mul]
      field_simp
    rw [this, map_mul, map_inv₀, mul_inv_le_iff₀ hx0, one_mul]
    exact hx2 _ (g2 _ _ hij)
  · by_cases h3 : a = j ∧ c = i
    · obtain ⟨rfl, rfl⟩ := h3
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right, hs]
      have : ((s c * x : kˣ) : k) * g.val c a * ((s c : k))⁻¹ = x * g.val c a := by
        rw [Units.val_mul]
        field_simp
      have h4 : valuation k (x * g.val c a) < 1 := by
        rw [map_mul]
        exact (mul_le_of_le_one_right' (g1 _ _)).trans_lt hx1
      rw [this]
      exact ⟨h4.le, fun _ => h4⟩
    · have hb := (block_ne_iff h).2 ⟨hac, h2, h3⟩
      rw [← block_swap₂ a, ← block_swap₂ c] at hb
      rw [(mem_Mf C h g).1 hg.1 _ _ hb]
      simp
end Main
end UpperTheory.V.AlgebraTools.FactBlock
end
end

set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
noncomputable section
open UpperTheory.V.AlgebraTools.FactBlock
namespace UpperTheory.V.AlgebraTools
theorem _root_.solution :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (C : Subgroup 𝓀[k]ˣ) (i j : Fin n), (j : ℕ) = i + 1 → ∃ F : LeviFact (iwC k n C), (∀ g : GL (Fin n) k, g ∈ F.Mf ↔ ∀ a b : Fin n, a ≠ b → ¬ (a = i ∧ b = j) → ¬ (a = j ∧ b = i) → (g : Matrix (Fin n) (Fin n) k) a b = 0) ∧ F.Pos (pm k n (Equiv.swap i j)) ∧ (∀ t : Fin n → kˣ, Dom t → F.Pos (diagT k (Fin n) t) ∧ (valuation k (t i : k) = valuation k (t j : k) → F.NormJ (diagT k (Fin n) t))) ∧ ∀ x : kˣ, IsUnif x → F.Pos (pm k n (Equiv.swap i j) * pw x (fund n j)) ∧ F.NormJ (pm k n (Equiv.swap i j) * pw x (fund n j)) := by
  intro k _ _ _ _ n C i j h
  refine ⟨FF C h, fun g => ?_, ?_, fun t ht => ⟨?_, fun hv g hg => ⟨conj_diag C h t hv g hg, ?_⟩⟩,
    fun x hx => ⟨?_, fun g hg => ⟨?_, ?_⟩⟩⟩
  · rw [mem_Mf]
    exact ⟨fun H a b h1 h2 h3 => H a b ((block_ne_iff h).2 ⟨h1, h2, h3⟩), fun H a b hab =>
      H a b ((block_ne_iff h).1 hab).1 ((block_ne_iff h).1 hab).2.1 ((block_ne_iff h).1 hab).2.2⟩
  · simpa using pos_mono C h (Equiv.swap i j) (Equiv.swap_inv i j) block_swap₂ 1 dom_one
  · simpa using pos_mono C h 1 inv_one (fun _ => rfl) t ht
  · have := conj_diag C h t⁻¹ (by simp [hv]) g hg
    simpa only [map_inv, inv_inv] using this
  · refine pos_mono C h (Equiv.swap i j) (Equiv.swap_inv i j) block_swap₂ _ fun a c hac => ?_
    have h1 := (unif_val hx).1.le
    have hac' : (a : ℕ) ≤ c := hac
    unfold fund
    split_ifs
    · exact le_rfl
    · simpa using h1
    · omega
    · exact le_rfl
  · unfold pw
    rw [pm_diag]
    refine conj_swap C h hx _ ?_ g hg
    simp [fund, h]
  · have := conj_swap C h hx (fun a => x ^ fund n j a)⁻¹ (by
      have hij : i < j := by rw [Fin.lt_def]; omega
      simp [fund, hij]) g hg
    have e : (pm k n (Equiv.swap i j) * pw x (fund n j))⁻¹ =
        diagT k (Fin n) (fun a => x ^ fund n j a)⁻¹ * pm k n (Equiv.swap i j) := by
      rw [_root_.mul_inv_rev, ← map_inv (pm k n), Equiv.swap_inv, map_inv]
      rfl
    rw [← e, inv_inv] at this
    exact this
end UpperTheory.V.AlgebraTools
