-- Prove2me | solution 1 for GlobalTheory.LowDet.det_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:21:37.484172+00:00
-- url     : https://prove2.me/submissions/7d4ef2e0-7b22-4f9e-aaf0-a91ae300944a

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_71.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetMemSpanAdjugate
import Definitions.hex_75.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetNeZeroOfLowestFormNeZeroPresentation
import Theorems.hex_39.hex_9d.Thm_GlobalTheory_LowDet_mem_rows
import Theorems.hex_1c.hex_98.Thm_GlobalTheory_LowDet_det_relations
import Theorems.hex_25.hex_8b.Thm_GlobalTheory_LowDet_det_block
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_LowDet_generate
import Theorems.hex_d1.hex_77.Thm_GlobalTheory_LowDet_lift_exact
import Theorems.hex_27.hex_22.Thm_GlobalTheory_LowDet_det_expand
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Matrix GlobalTheory.NewPrime
open GlobalTheory GlobalTheory.LowDet
namespace GlobalTheory.LowDet
theorem _root_.solution : ∀ (A B : Type) [CommRing A] [CommRing B] (π : B →+* A) (x y : B) (μ : Type) [Fintype μ] (a a' : ℕ) (Φ' : Matrix (Fin a') (Fin a') B) (u t : μ → Fin a' → B) (η : μ → B) (Φ : Matrix (Fin a) (Fin a) A) (E : Matrix (Fin a) (Fin a') A) (U : μ → Fin a → A) (k : μ → A) (l₀ : Fin a), Function.Surjective π → (∀ b, π b = 0 → b ∈ Ideal.span {x, y}) → π x = 0 → π y = 0 → x * x = 0 → y ^ Fintype.card μ = 0 → (∀ f, x * y ^ (Fintype.card μ - 1) * f = 0 → π f = 0) → (∀ j, π (η j) = 1) → (∀ j, x • u j - (y * η j) • t j ∈ what₂ Φ') → what₂ E ⊔ (what₂ (Φ'.map π) ⊔ what₂ (fun j c => π (t j c))) = ⊤ → (∀ b, (Φ * E) b ∈ what₂ (Φ'.map π) ⊔ what₂ (fun j c => π (t j c))) → (∀ j, (fun c => π (u j c)) - Matrix.vecMul (U j) E ∈ what₂ (Φ'.map π) ⊔ what₂ (fun j c => π (t j c))) → ∑ j, k j • (fun c => π (t j c)) ∈ what₂ (Φ'.map π) → ∑ j, k j * ∑ c, U j c * Φ.adjugate c l₀ ≠ 0 → Φ'.det ≠ 0 := by
  classical
  intro A B _ _ π x y μ _ a a' Φ' u t η Φ E U k l₀ hπ hker hx0 hy0 hx hy hann hη hrel hgen hΦE hu hk hne hdet
  set s := Function.surjInv hπ
  have hs : ∀ a, π (s a) = a := Function.surjInv_eq hπ
  set tπ : Matrix μ (Fin a') A := fun j c => π (t j c) with htπ
  set G : Matrix (Fin a ⊕ μ) (Fin a') B := fromRows (fun b c => s (E b c)) (fun j c => η j * t j c) with hGdef
  have hGπ : G.map π = fromRows E tπ := by
    ext (i | i) c
    · exact hs (E i c)
    · show π (η i * t i c) = π (t i c)
      rw [map_mul, hη, one_mul]
  have hgen' : ∀ v₀ : Fin a' → A, ∃ w₀ : Fin a ⊕ μ → A, v₀ - w₀ ᵥ* G.map π ∈ what₂ (Φ'.map π) := by
    intro v₀
    have hv : v₀ ∈ what₂ E ⊔ (what₂ (Φ'.map π) ⊔ what₂ tπ) := hgen ▸ Submodule.mem_top
    obtain ⟨e, he, f, hf, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨g, hg, h, hh, rfl⟩ := Submodule.mem_sup.1 hf
    obtain ⟨α, rfl⟩ := (mem_rows E e).1 he
    obtain ⟨β, rfl⟩ := (mem_rows tπ h).1 hh
    refine ⟨Sum.elim α β, ?_⟩
    rw [hGπ, Matrix.sumElim_vecMul_fromRows]
    convert hg using 1
    abel
  have hG : ∀ v, ∃ w z, v = w ᵥ* G + z ᵥ* Φ' := fun v =>
    generate π x y hπ hker G Φ' ⟨2, by rw [pow_two]; exact hx⟩ ⟨_, hy⟩ hgen' v
  have hr : ∀ b, ∃ r : μ → A, Φ b ᵥ* E - r ᵥ* tπ ∈ what₂ (Φ'.map π) := by
    intro b
    obtain ⟨f, hf, g, hg, hfg⟩ := Submodule.mem_sup.1 (hΦE b)
    obtain ⟨r, rfl⟩ := (mem_rows tπ g).1 hg
    refine ⟨r, ?_⟩
    have e : (Φ * E) b = Φ b ᵥ* E := by
      funext c; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
    rw [← e, ← hfg, add_sub_cancel_right]
    exact hf
  choose r hr using hr
  set C : Matrix (Fin a) μ A := fun b => -r b with hC
  have hD : ∀ b, ∃ d : Fin a ⊕ μ → B,
      π ∘ d = Sum.elim ((Φ.updateRow l₀ 0) b) ((C.updateRow l₀ k) b) ∧ d ᵥ* G ∈ what₂ Φ' := by
    intro b
    have hmem : π ∘ (0 : Fin a' → B) - Sum.elim ((Φ.updateRow l₀ 0) b) ((C.updateRow l₀ k) b) ᵥ* G.map π
        ∈ what₂ (Φ'.map π) := by
      rw [hGπ, Matrix.sumElim_vecMul_fromRows]
      by_cases hb : b = l₀
      · subst hb
        have := neg_mem hk
        convert this using 1
        simp [htπ]
        exact Matrix.vecMul_eq_sum _ _
      · have := neg_mem (hr b)
        convert this using 1
        rw [Matrix.updateRow_ne hb, Matrix.updateRow_ne hb]
        show π ∘ (0 : Fin a' → B) - (Φ b ᵥ* E + (-r b) ᵥ* tπ) = -(Φ b ᵥ* E - r b ᵥ* tπ)
        have h0 : π ∘ (0 : Fin a' → B) = 0 := funext fun _ => map_zero π
        rw [Matrix.neg_vecMul, h0]
        abel
    obtain ⟨d, hd, hd'⟩ := lift_exact π x y hπ hker G Φ' hx0 hy0 hG 0 _ hmem
    refine ⟨d, hd, ?_⟩
    simpa using neg_mem hd'
  choose D hDπ hD using hD
  have hσ : ∀ j, ∃ σ : μ → A, (fun c => π (u j c)) - U j ᵥ* E - σ ᵥ* tπ ∈ what₂ (Φ'.map π) := by
    intro j
    obtain ⟨f, hf, g, hg, hfg⟩ := Submodule.mem_sup.1 (hu j)
    obtain ⟨σ, rfl⟩ := (mem_rows tπ g).1 hg
    exact ⟨σ, by rw [← hfg, add_sub_cancel_right]; exact hf⟩
  choose σ hσ using hσ
  have hW : ∀ j, ∃ wj : Fin a ⊕ μ → B, π ∘ wj = Sum.elim (U j) (σ j) ∧ u j - wj ᵥ* G ∈ what₂ Φ' := by
    intro j
    apply lift_exact π x y hπ hker G Φ' hx0 hy0 hG (u j)
    rw [hGπ, Matrix.sumElim_vecMul_fromRows, ← sub_sub]
    exact hσ j
  choose W hWπ hW using hW
  set W' : Matrix μ (Fin a ⊕ μ) B := Matrix.of fun j => -W j with hW'
  set T : Matrix (Fin a ⊕ μ) (Fin a ⊕ μ) B :=
    fromRows D (y • fromCols (0 : Matrix μ (Fin a) B) (1 : Matrix μ μ B) + x • W') with hTdef
  have hT : ∀ i, T i ᵥ* G ∈ what₂ Φ' := by
    rintro (b | j)
    · exact hD b
    · have e1 : (fromCols (0 : Matrix μ (Fin a) B) (1 : Matrix μ μ B)) j = Pi.single (Sum.inr j) 1 := by
        funext i
        rcases i with i | i
        · simp
        · by_cases h : i = j
          · rw [h]; simp
          · simp [h, Ne.symm h]
      have hTj : T (Sum.inr j) = y • Pi.single (Sum.inr j) 1 + x • (-W j) := by
        show y • (fromCols (0 : Matrix μ (Fin a) B) (1 : Matrix μ μ B)) j + x • W' j = _
        rw [e1]
        rfl
      have hGr : G.row (Sum.inr j) = η j • t j := by
        funext c
        rfl
      have e : T (Sum.inr j) ᵥ* G = -(x • u j - (y * η j) • t j) + x • (u j - W j ᵥ* G) := by
        rw [hTj, Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul, Matrix.single_one_vecMul,
          Matrix.neg_vecMul, hGr]
        funext c
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]
        ring
      rw [e]
      exact add_mem (neg_mem (hrel j)) (Submodule.smul_mem _ x (hW j))
  have hTdet := det_relations Φ' G T hG hT hdet
  rw [hTdef, det_expand x y hx hy D W'] at hTdet
  apply hne
  refine Eq.trans ?_ (hann _ hTdet)
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hN : π.mapMatrix ((fromRows D (fromCols (0 : Matrix μ (Fin a) B) (1 : Matrix μ μ B))).updateRow
      (Sum.inr j) (W' j)) =
      (fromBlocks (Φ.updateRow l₀ 0) (C.updateRow l₀ k) 0 1).updateRow (Sum.inr j)
        (Sum.elim (-U j) (-σ j)) := by
    ext (i | i) (c | c)
    · rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateRow_ne Sum.inl_ne_inr,
        Matrix.updateRow_ne Sum.inl_ne_inr, Matrix.fromBlocks_apply₁₁]
      exact congrFun (hDπ i) (Sum.inl c)
    · rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateRow_ne Sum.inl_ne_inr,
        Matrix.updateRow_ne Sum.inl_ne_inr, Matrix.fromBlocks_apply₁₂]
      exact congrFun (hDπ i) (Sum.inr c)
    · by_cases hi : i = j
      · rw [hi, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateRow_self, Matrix.updateRow_self]
        show π (-(W j (Sum.inl c))) = -(U j c)
        rw [map_neg]
        exact congrArg Neg.neg (congrFun (hWπ j) (Sum.inl c))
      · have h : (Sum.inr i : Fin a ⊕ μ) ≠ Sum.inr j := fun h => hi (Sum.inr_injective h)
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateRow_ne h, Matrix.updateRow_ne h,
          Matrix.fromBlocks_apply₂₁]
        show π ((0 : Matrix μ (Fin a) B) i c) = (0 : Matrix μ (Fin a) A) i c
        simp
    · by_cases hi : i = j
      · rw [hi, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateRow_self, Matrix.updateRow_self]
        show π (-(W j (Sum.inr c))) = -(σ j c)
        rw [map_neg]
        exact congrArg Neg.neg (congrFun (hWπ j) (Sum.inr c))
      · have h : (Sum.inr i : Fin a ⊕ μ) ≠ Sum.inr j := fun h => hi (Sum.inr_injective h)
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateRow_ne h, Matrix.updateRow_ne h,
          Matrix.fromBlocks_apply₂₂]
        show π ((1 : Matrix μ μ B) i c) = (1 : Matrix μ μ A) i c
        rw [Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
  rw [RingHom.map_det, hN, det_block]
  simp [Finset.sum_neg_distrib]
end GlobalTheory.LowDet
