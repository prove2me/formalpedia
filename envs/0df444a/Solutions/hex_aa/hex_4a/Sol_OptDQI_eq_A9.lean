-- Prove2me | solution 1 for OptDQI.eq_A9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:28:57.390642+00:00
-- url     : https://prove2.me/submissions/a77858af-c8e1-464b-b867-30ca28932e0c

import Mathlib
import Definitions.hex_c7.hex_f4.Def_OptDQI_XP
import Theorems.hex_79.hex_f1.Thm_OptDQI_theorem_IV_4
import Theorems.hex_08.hex_c5.Thm_OptDQI_corollary_E_1

open OptDQI
namespace A9Aux

lemma pi0_tensor {j : ℕ} (r : V j) (σ : ZMod 2 × ZMod 2) : pi0 (tensor r σ) = r := by
  simp [pi0, tensor]

lemma pi1_tensor {j : ℕ} (r : V j) (σ : ZMod 2 × ZMod 2) : pi1 (tensor r σ) = σ := by
  simp [pi1, tensor]

lemma tensor_pi {j : ℕ} (w : V (j + 1)) : tensor (pi0 w) (pi1 w) = w := by
  simp [pi0, pi1, tensor]

lemma ip_split {j : ℕ} (w : V (j + 1)) :
    ip w.1 w.2 = ip (pi0 w).1 (pi0 w).2 + (pi1 w).1 * (pi1 w).2 := by
  simp [ip, pi0, pi1, Fin.sum_univ_castSucc, Fin.init]

lemma prod_ne_one : ∀ σ : ZMod 2 × ZMod 2, σ ≠ ((1 : ZMod 2), (1 : ZMod 2)) → σ.1 * σ.2 = 0 := by
  decide

lemma zmod2_cases : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide

lemma memR_iff {j : ℕ} (w : V (j + 1)) :
    w ∈ Rset (j + 1) ↔
      (if pi1 w = ((1 : ZMod 2), (1 : ZMod 2)) then pi0 w ∈ Sset j else pi0 w ∈ Rset j) := by
  show ip w.1 w.2 = 0 ↔ _
  rw [ip_split]
  split_ifs with h
  · rw [h]
    show _ ↔ ip (pi0 w).1 (pi0 w).2 = 1
    rcases zmod2_cases (ip (pi0 w).1 (pi0 w).2) with h' | h' <;> rw [h'] <;> decide
  · rw [prod_ne_one _ h, add_zero]
    rfl

lemma memS_iff {j : ℕ} (w : V (j + 1)) :
    w ∈ Sset (j + 1) ↔
      (if pi1 w = ((1 : ZMod 2), (1 : ZMod 2)) then pi0 w ∈ Rset j else pi0 w ∈ Sset j) := by
  show ip w.1 w.2 = 1 ↔ _
  rw [ip_split]
  split_ifs with h
  · rw [h]
    show _ ↔ ip (pi0 w).1 (pi0 w).2 = 0
    rcases zmod2_cases (ip (pi0 w).1 (pi0 w).2) with h' | h' <;> rw [h'] <;> decide
  · rw [prod_ne_one _ h, add_zero]
    rfl

/-- `(r, σ) ↦ r ⊗ σ` is a bijection. -/
def tensorEquiv (j : ℕ) : V j × (ZMod 2 × ZMod 2) ≃ V (j + 1) where
  toFun p := tensor p.1 p.2
  invFun w := (pi0 w, pi1 w)
  left_inv p := by simp [pi0_tensor, pi1_tensor]
  right_inv w := tensor_pi w

lemma tensor_mem_iff {j : ℕ} (A : Set (V (j + 1))) (r : V j) (σ : ZMod 2 × ZMod 2) :
    tensor r σ ∈ A ↔ r ∈ aPrime A σ := by
  constructor
  · intro h
    exact ⟨tensor r σ, ⟨h, pi1_tensor r σ⟩, pi0_tensor r σ⟩
  · rintro ⟨w, ⟨hwA, hwσ⟩, rfl⟩
    have : tensor (pi0 w) σ = w := by
      rw [← (show pi1 w = σ from hwσ)]; exact tensor_pi w
    rw [this]; exact hwA

lemma ncard_eq_sum {α : Type*} [Fintype α] (s : Set α) [DecidablePred (· ∈ s)] :
    s.ncard = ∑ u, if u ∈ s then 1 else 0 := by
  rw [← Finset.card_filter, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

open Classical in
/-- Counting through the recursive structure: `|A ∩ T| = Σ_σ |A'_σ ∩ T_σ|`. -/
lemma ncard_inter_split {j : ℕ} (A : Set (V (j + 1))) (T : Set (V (j + 1)))
    (Tσ : ZMod 2 × ZMod 2 → Set (V j)) (hT : ∀ r σ, tensor r σ ∈ T ↔ r ∈ Tσ σ) :
    (A ∩ T).ncard = ∑ σ, (aPrime A σ ∩ Tσ σ).ncard := by
  rw [ncard_eq_sum, ← (tensorEquiv j).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [ncard_eq_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  show (if tensor r σ ∈ A ∩ T then 1 else 0) = if r ∈ aPrime A σ ∩ Tσ σ then 1 else 0
  simp only [Set.mem_inter_iff, tensor_mem_iff, hT]

/-! ### Cardinalities of affine subspaces -/

lemma ncard_affine {m : ℕ} (B : AffineSubspace (ZMod 2) (V m)) (hB : (B : Set (V m)).Nonempty) :
    (B : Set (V m)).ncard = 2 ^ Module.finrank (ZMod 2) B.direction := by
  obtain ⟨p, hp⟩ := hB
  have h1 : (B : Set (V m)) = (fun v => v + p) '' (B.direction : Set (V m)) := by
    ext u
    constructor
    · intro hu
      refine ⟨u - p, ?_, sub_add_cancel u p⟩
      have := AffineSubspace.vsub_mem_direction hu hp
      simpa [vsub_eq_sub] using this
    · rintro ⟨v, hv, rfl⟩
      have := AffineSubspace.vadd_mem_of_mem_direction hv hp
      simpa [vadd_eq_add] using this
  rw [h1, Set.ncard_image_of_injective _ (add_left_injective p), ← Nat.card_coe_set_eq]
  have := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := B.direction)
  rw [Nat.card_zmod] at this
  exact this

lemma ncard_affine' (B : AffineSubspace (ZMod 2) (ZMod 2 × ZMod 2))
    (hB : (B : Set (ZMod 2 × ZMod 2)).Nonempty) :
    (B : Set (ZMod 2 × ZMod 2)).ncard = 2 ^ Module.finrank (ZMod 2) B.direction := by
  obtain ⟨p, hp⟩ := hB
  have h1 : (B : Set (ZMod 2 × ZMod 2)) = (fun v => v + p) '' (B.direction : Set (ZMod 2 × ZMod 2)) := by
    ext u
    constructor
    · intro hu
      refine ⟨u - p, ?_, sub_add_cancel u p⟩
      have := AffineSubspace.vsub_mem_direction hu hp
      simpa [vsub_eq_sub] using this
    · rintro ⟨v, hv, rfl⟩
      have := AffineSubspace.vadd_mem_of_mem_direction hv hp
      simpa [vadd_eq_add] using this
  rw [h1, Set.ncard_image_of_injective _ (add_left_injective p), ← Nat.card_coe_set_eq]
  have := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := B.direction)
  rw [Nat.card_zmod] at this
  exact this

lemma coe_mk'_eq {m : ℕ} (p : V m) (W : Submodule (ZMod 2) (V m)) :
    (AffineSubspace.mk' p W : Set (V m)) = (fun w => p + w) '' (W : Set (V m)) := by
  ext v
  simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Set.mem_image]
  constructor
  · intro h; exact ⟨v - p, h, by abel⟩
  · rintro ⟨w, hw, rfl⟩; simpa using hw

lemma sum4 (g : ZMod 2 × ZMod 2 → ℝ) :
    ∑ σ, g σ = g (0, 0) + g (0, 1) + g (1, 0) + g (1, 1) := by
  rw [Fintype.sum_prod_type]
  show ∑ x : Fin 2, ∑ y : Fin 2, g (x, y) = _
  simp only [Fin.sum_univ_two]
  rw [← add_assoc]
  rfl


lemma sum4N (g : ZMod 2 × ZMod 2 → ℕ) :
    ∑ σ, g σ = g (0, 0) + g (0, 1) + g (1, 0) + g (1, 1) := by
  rw [Fintype.sum_prod_type]
  show ∑ x : Fin 2, ∑ y : Fin 2, g (x, y) = _
  simp only [Fin.sum_univ_two]
  rw [← add_assoc]
  rfl

/-! ### Products `C ⊗ F` -/

lemma pi0_aff {j : ℕ} (t : ZMod 2) (a b c : V (j + 1)) :
    pi0 (t • (a -ᵥ b) +ᵥ c) = t • (pi0 a -ᵥ pi0 b) +ᵥ pi0 c := by
  simp only [vsub_eq_sub, vadd_eq_add]
  ext i <;> simp [pi0, Fin.init]

lemma pi1_aff {j : ℕ} (t : ZMod 2) (a b c : V (j + 1)) :
    pi1 (t • (a -ᵥ b) +ᵥ c) = t • (pi1 a -ᵥ pi1 b) +ᵥ pi1 c := by
  simp only [vsub_eq_sub, vadd_eq_add]
  ext <;> simp [pi1]

/-- `C ⊗ F = {w : π₀ w ∈ C, π₁ w ∈ F}`. -/
def prodAff {j : ℕ} (C : AffineSubspace (ZMod 2) (V j))
    (F : AffineSubspace (ZMod 2) (ZMod 2 × ZMod 2)) : AffineSubspace (ZMod 2) (V (j + 1)) where
  carrier := {w | pi0 w ∈ C ∧ pi1 w ∈ F}
  smul_vsub_vadd_mem' t w₁ w₂ w₃ h₁ h₂ h₃ := by
    show pi0 (t • (w₁ -ᵥ w₂) +ᵥ w₃) ∈ C ∧ pi1 (t • (w₁ -ᵥ w₂) +ᵥ w₃) ∈ F
    rw [pi0_aff, pi1_aff]
    exact ⟨C.smul_vsub_vadd_mem t h₁.1 h₂.1 h₃.1, F.smul_vsub_vadd_mem t h₁.2 h₂.2 h₃.2⟩

lemma mem_prodAff {j : ℕ} {C : AffineSubspace (ZMod 2) (V j)}
    {F : AffineSubspace (ZMod 2) (ZMod 2 × ZMod 2)} {w : V (j + 1)} :
    w ∈ (prodAff C F : Set (V (j + 1))) ↔ pi0 w ∈ C ∧ pi1 w ∈ F := Iff.rfl

lemma aPrime_prodAff {j : ℕ} (C : AffineSubspace (ZMod 2) (V j))
    (F : AffineSubspace (ZMod 2) (ZMod 2 × ZMod 2)) (σ : ZMod 2 × ZMod 2) [Decidable (σ ∈ F)] :
    aPrime (prodAff C F : Set (V (j + 1))) σ = if σ ∈ F then (C : Set (V j)) else ∅ := by
  ext r
  constructor
  · rintro ⟨w, ⟨hw, hwσ⟩, rfl⟩
    have hwσ' : pi1 w = σ := hwσ
    rw [mem_prodAff] at hw
    rw [if_pos (hwσ' ▸ hw.2)]
    exact hw.1
  · intro hr
    by_cases hσ : σ ∈ F
    · rw [if_pos hσ] at hr
      refine ⟨tensor r σ, ⟨?_, pi1_tensor r σ⟩, pi0_tensor r σ⟩
      rw [mem_prodAff, pi0_tensor, pi1_tensor]
      exact ⟨hr, hσ⟩
    · rw [if_neg hσ] at hr
      exact hr.elim

lemma prodAff_nonempty {j : ℕ} {C : AffineSubspace (ZMod 2) (V j)}
    {F : AffineSubspace (ZMod 2) (ZMod 2 × ZMod 2)} (hC : (C : Set (V j)).Nonempty)
    (hF : (F : Set (ZMod 2 × ZMod 2)).Nonempty) : (prodAff C F : Set (V (j + 1))).Nonempty := by
  obtain ⟨r, hr⟩ := hC
  obtain ⟨σ, hσ⟩ := hF
  refine ⟨tensor r σ, ?_⟩
  rw [mem_prodAff, pi0_tensor, pi1_tensor]
  exact ⟨hr, hσ⟩

open Classical in
lemma prodAff_inter_ncard {j : ℕ} (C : AffineSubspace (ZMod 2) (V j))
    (F : AffineSubspace (ZMod 2) (ZMod 2 × ZMod 2)) (T : Set (V (j + 1)))
    (Tσ : ZMod 2 × ZMod 2 → Set (V j)) (hT : ∀ r σ, tensor r σ ∈ T ↔ r ∈ Tσ σ) :
    ((prodAff C F : Set (V (j + 1))) ∩ T).ncard =
      ∑ σ, if σ ∈ F then ((C : Set (V j)) ∩ Tσ σ).ncard else 0 := by
  rw [ncard_inter_split _ T Tσ hT]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [aPrime_prodAff]
  split_ifs
  · rfl
  · rw [Set.empty_inter, Set.ncard_empty]

lemma hT_univ {j : ℕ} : ∀ (r : V j) (σ : ZMod 2 × ZMod 2),
    tensor r σ ∈ (Set.univ : Set (V (j + 1))) ↔ r ∈ (fun _ => (Set.univ : Set (V j))) σ :=
  fun _ _ => by simp

lemma hT_R {j : ℕ} : ∀ (r : V j) (σ : ZMod 2 × ZMod 2),
    tensor r σ ∈ Rset (j + 1) ↔
      r ∈ (fun σ => if σ = ((1 : ZMod 2), (1 : ZMod 2)) then Sset j else Rset j) σ := by
  intro r σ
  show _ ↔ r ∈ (if σ = ((1 : ZMod 2), (1 : ZMod 2)) then Sset j else Rset j)
  rw [memR_iff, pi0_tensor, pi1_tensor]
  split_ifs <;> rfl

lemma hT_S {j : ℕ} : ∀ (r : V j) (σ : ZMod 2 × ZMod 2),
    tensor r σ ∈ Sset (j + 1) ↔
      r ∈ (fun σ => if σ = ((1 : ZMod 2), (1 : ZMod 2)) then Rset j else Sset j) σ := by
  intro r σ
  show _ ↔ r ∈ (if σ = ((1 : ZMod 2), (1 : ZMod 2)) then Rset j else Sset j)
  rw [memS_iff, pi0_tensor, pi1_tensor]
  split_ifs <;> rfl

open Classical in
lemma prodAff_dim {j : ℕ} (C : AffineSubspace (ZMod 2) (V j))
    (F : AffineSubspace (ZMod 2) (ZMod 2 × ZMod 2)) (hC : (C : Set (V j)).Nonempty)
    (hF : (F : Set (ZMod 2 × ZMod 2)).Nonempty) (f : ℕ)
    (hFc : (∑ σ : ZMod 2 × ZMod 2, if σ ∈ F then 1 else 0) = 2 ^ f) :
    Module.finrank (ZMod 2) (prodAff C F).direction = Module.finrank (ZMod 2) C.direction + f := by
  have h1 := prodAff_inter_ncard C F Set.univ (fun _ => Set.univ) hT_univ
  simp only [Set.inter_univ] at h1
  rw [ncard_affine _ (prodAff_nonempty hC hF), ncard_affine _ hC] at h1
  have h2 : (∑ σ : ZMod 2 × ZMod 2, if σ ∈ F then 2 ^ Module.finrank (ZMod 2) C.direction else 0) =
      (∑ σ : ZMod 2 × ZMod 2, if σ ∈ F then 1 else 0) * 2 ^ Module.finrank (ZMod 2) C.direction := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    split_ifs <;> simp
  rw [h2, hFc, ← pow_add, add_comm f] at h1
  exact Nat.pow_right_injective (le_refl 2) h1

/-! ### Small affine subspaces of `𝔽₂²` -/

/-- `{σ : σ₁ = c}`. -/
def Fline (c : ZMod 2) : AffineSubspace (ZMod 2) (ZMod 2 × ZMod 2) :=
  AffineSubspace.mk' (c, 0) (LinearMap.ker (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)))

lemma mem_Fline (c : ZMod 2) (σ : ZMod 2 × ZMod 2) : σ ∈ Fline c ↔ σ.1 = c := by
  simp only [Fline, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, LinearMap.fst_apply,
    Prod.fst_sub, sub_eq_zero]

/-- `{p}`. -/
def Fpt (p : ZMod 2 × ZMod 2) : AffineSubspace (ZMod 2) (ZMod 2 × ZMod 2) :=
  AffineSubspace.mk' p ⊥

lemma mem_Fpt (p σ : ZMod 2 × ZMod 2) : σ ∈ Fpt p ↔ σ = p := by
  simp only [Fpt, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_bot, sub_eq_zero]

lemma Fline_ne (c : ZMod 2) : ((Fline c : AffineSubspace (ZMod 2) (ZMod 2 × ZMod 2)) :
    Set (ZMod 2 × ZMod 2)).Nonempty := AffineSubspace.mk'_nonempty _ _

lemma Fpt_ne (p : ZMod 2 × ZMod 2) : ((Fpt p : AffineSubspace (ZMod 2) (ZMod 2 × ZMod 2)) :
    Set (ZMod 2 × ZMod 2)).Nonempty := AffineSubspace.mk'_nonempty _ _

lemma top_ne' : (((⊤ : AffineSubspace (ZMod 2) (ZMod 2 × ZMod 2))) :
    Set (ZMod 2 × ZMod 2)).Nonempty := ⟨0, AffineSubspace.mem_top _ _ _⟩

lemma finrank_V (m : ℕ) : Module.finrank (ZMod 2) (V m) = 2 * m := by
  simp [V, Module.finrank_prod]
  ring

lemma top_nonempty (m : ℕ) : (((⊤ : AffineSubspace (ZMod 2) (V m))) : Set (V m)).Nonempty :=
  ⟨0, AffineSubspace.mem_top _ _ _⟩

lemma finrank_top_dir (m : ℕ) :
    Module.finrank (ZMod 2) (⊤ : AffineSubspace (ZMod 2) (V m)).direction = 2 * m := by
  rw [AffineSubspace.direction_top, finrank_top, finrank_V]

lemma RS_partition {m : ℕ} (X : Set (V m)) :
    (X ∩ Rset m).ncard + (X ∩ Sset m).ncard = X.ncard := by
  have h : X ∩ Sset m = X \ Rset m := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_sdiff]
    have : w ∈ Sset m ↔ w ∉ Rset m := by
      show ip w.1 w.2 = 1 ↔ ¬ ip w.1 w.2 = 0
      rcases zmod2_cases (ip w.1 w.2) with h | h <;> rw [h] <;> decide
    rw [this]
  rw [h]
  exact Set.ncard_inter_add_ncard_sdiff_eq_ncard X (Rset m)

lemma R0_top : (((⊤ : AffineSubspace (ZMod 2) (V 0))) : Set (V 0)) ∩ Rset 0 =
    (((⊤ : AffineSubspace (ZMod 2) (V 0))) : Set (V 0)) := by
  ext w
  simp only [Set.mem_inter_iff, and_iff_left_iff_imp]
  intro _
  show ip w.1 w.2 = 0
  simp [ip]

lemma ncard_top0 : (((⊤ : AffineSubspace (ZMod 2) (V 0))) : Set (V 0)).ncard = 1 := by
  rw [ncard_affine _ (top_nonempty 0), finrank_top_dir]
  rfl

open Classical in
lemma card_Fline (c : ZMod 2) : (∑ σ : ZMod 2 × ZMod 2, if σ ∈ Fline c then 1 else 0) = 2 ^ 1 := by
  rw [sum4N]
  simp only [mem_Fline]
  rcases zmod2_cases c with rfl | rfl <;> decide

open Classical in
lemma card_Fpt (p : ZMod 2 × ZMod 2) : (∑ σ : ZMod 2 × ZMod 2, if σ ∈ Fpt p then 1 else 0) = 2 ^ 0 := by
  simp only [mem_Fpt]
  rw [Finset.sum_ite_eq']
  simp

open Classical in
lemma card_Ftop : (∑ σ : ZMod 2 × ZMod 2,
    if σ ∈ (⊤ : AffineSubspace (ZMod 2) (ZMod 2 × ZMod 2)) then 1 else 0) = 2 ^ 2 := by
  simp only [AffineSubspace.mem_top, if_true]
  rfl

/-- Optimal subspaces for `R_m`: for `m ≤ d ≤ 2m` there is a `d`-dimensional affine subspace
with `|T ∩ R_m| = 2^{d-1} + 2^{m-1}`. -/
lemma Ropt : ∀ m d : ℕ, m ≤ d → d ≤ 2 * m → ∃ T : AffineSubspace (ZMod 2) (V m),
    (T : Set (V m)).Nonempty ∧ Module.finrank (ZMod 2) T.direction = d ∧
      2 * ((T : Set (V m)) ∩ Rset m).ncard = 2 ^ d + 2 ^ m := by
  intro m
  induction m with
  | zero =>
    intro d h1 h2
    have hd : d = 0 := by omega
    subst hd
    refine ⟨⊤, top_nonempty 0, by rw [finrank_top_dir], ?_⟩
    rw [R0_top, ncard_top0]
    rfl
  | succ m IH =>
    classical
    intro d h1 h2
    by_cases hdm : d = m + 1
    · subst hdm
      obtain ⟨T, hT, hTd, hTc⟩ := IH m le_rfl (by omega)
      refine ⟨prodAff T (Fline 0), prodAff_nonempty hT (Fline_ne 0), ?_, ?_⟩
      · rw [prodAff_dim T (Fline 0) hT (Fline_ne 0) 1 (card_Fline 0), hTd]
      · rw [prodAff_inter_ncard T (Fline 0) (Rset (m + 1)) _ hT_R, sum4N]
        simp only [mem_Fline]
        norm_num
        rw [pow_succ]
        omega
    · obtain ⟨T, hT, hTd, hTc⟩ := IH (d - 2) (by omega) (by omega)
      refine ⟨prodAff T ⊤, prodAff_nonempty hT top_ne', ?_, ?_⟩
      · rw [prodAff_dim T ⊤ hT top_ne' 2 card_Ftop, hTd]
        omega
      · rw [prodAff_inter_ncard T ⊤ (Rset (m + 1)) _ hT_R, sum4N]
        simp only [AffineSubspace.mem_top, if_true]
        norm_num
        have hp := RS_partition (T : Set (V m))
        rw [ncard_affine _ hT, hTd] at hp
        have e1 : 2 ^ d = 4 * 2 ^ (d - 2) := by
          rw [show d = (d - 2) + 2 by omega, pow_add]; norm_num; ring
        rw [e1, pow_succ]
        omega

/-- Subspaces of `R_m`: for `d ≤ m` there is a `d`-dimensional affine subspace inside `R_m`. -/
lemma Rin : ∀ m d : ℕ, d ≤ m → ∃ T : AffineSubspace (ZMod 2) (V m),
    (T : Set (V m)).Nonempty ∧ Module.finrank (ZMod 2) T.direction = d ∧
      ((T : Set (V m)) ∩ Rset m).ncard = 2 ^ d := by
  intro m
  induction m with
  | zero =>
    intro d h1
    have hd : d = 0 := by omega
    subst hd
    refine ⟨⊤, top_nonempty 0, by rw [finrank_top_dir], ?_⟩
    rw [R0_top, ncard_top0]; rfl
  | succ m IH =>
    classical
    intro d h1
    by_cases hdm : d = m + 1
    · subst hdm
      obtain ⟨T, hT, hTd, hTc⟩ := IH m le_rfl
      refine ⟨prodAff T (Fline 0), prodAff_nonempty hT (Fline_ne 0), ?_, ?_⟩
      · rw [prodAff_dim T (Fline 0) hT (Fline_ne 0) 1 (card_Fline 0), hTd]
      · rw [prodAff_inter_ncard T (Fline 0) (Rset (m + 1)) _ hT_R, sum4N]
        simp only [mem_Fline]
        norm_num
        rw [hTc, pow_succ]
        ring
    · obtain ⟨T, hT, hTd, hTc⟩ := IH d (by omega)
      refine ⟨prodAff T (Fpt (0, 0)), prodAff_nonempty hT (Fpt_ne _), ?_, ?_⟩
      · rw [prodAff_dim T (Fpt (0, 0)) hT (Fpt_ne _) 0 (card_Fpt _), hTd, add_zero]
      · rw [prodAff_inter_ncard T (Fpt (0, 0)) (Rset (m + 1)) _ hT_R, sum4N]
        simp only [mem_Fpt]
        norm_num
        exact hTc

end A9Aux

open A9Aux in
/-- Appendix A 1, eq. (A9) (arXiv:2510.10967v2, p. 43), as derived from (97): for every positive integer
$k$ and every codimension $0 \le s \le 2k$, Extended Prange's best overlap with the Maiorana–McFarland set,
$P[s] = \max_{C} |C \cap S_k| / |C|$ over nonempty affine $C \subseteq \mathbb F_2^{2k}$ of codimension $s$,
equals the (A9) value: $\tfrac12 - 2^{-(k+1)}$ ($s = 0$), $\tfrac12$ ($s = 1$),
$\tfrac12 + 2^{-(k-s+2)}$ ($1 < s \le k$), $1$ ($s > k$). -/
theorem solution (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ 2 * k) :
    xpOverlap k (Sset k) s = overlapTableA9 k s := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h2pos : ∀ n : ℕ, (0 : ℝ) < 2 ^ n := fun n => by positivity
  -- the cardinality of a nonempty affine subspace
  have hcard : ∀ C : AffineSubspace (ZMod 2) (V (j + 1)), (C : Set (V (j + 1))).Nonempty →
      ((C : Set (V (j + 1))).ncard : ℝ) = 2 ^ Module.finrank (ZMod 2) C.direction := by
    intro C hC
    rw [ncard_affine C hC]; push_cast; rfl
  -- upper bound: Theorem IV.4
  have hub : ∀ C : AffineSubspace (ZMod 2) (V (j + 1)), (C : Set (V (j + 1))).Nonempty →
      Module.finrank (ZMod 2) C.direction + s = 2 * (j + 1) →
      overlapFrac C (Sset (j + 1)) ≤ overlapTableA9 (j + 1) s := by
    intro C hC hd
    set d := Module.finrank (ZMod 2) C.direction with hdd
    obtain ⟨h1, h2, h3, h4⟩ := theorem_IV_4 (j + 1) d hk C hC rfl
    unfold overlapFrac
    rw [hcard C hC, div_le_iff₀ (h2pos _), ← hdd]
    unfold overlapTableA9
    split_ifs with hs0 hs1 hsk
    · -- `s = 0`
      have h := h4 (by omega)
      have e1 : (2 : ℝ) ^ ((2 * ((j + 1 : ℕ) : ℤ)) - 1) = 2 * 2 ^ j * 2 ^ j := by
        rw [show (2 * ((j + 1 : ℕ) : ℤ)) - 1 = ((2 * j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
        ring
      have e2 : (2 : ℝ) ^ (((j + 1 : ℕ) : ℤ) - 1) = 2 ^ j := by
        rw [show ((j + 1 : ℕ) : ℤ) - 1 = ((j : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      rw [e1, e2] at h
      have e3 : (2 : ℝ) ^ d = 4 * 2 ^ j * 2 ^ j := by
        rw [show d = 2 * j + 2 by omega]; ring
      have e4 : (2 : ℝ) ^ (j + 1 + 1) = 4 * 2 ^ j := by ring
      rw [e3, e4]
      have hx := h2pos j
      have : (1 / 2 - 1 / (4 * 2 ^ j)) * (4 * 2 ^ j * 2 ^ j) = 2 * 2 ^ j * 2 ^ j - (2 : ℝ) ^ j := by
        field_simp
        ring
      rw [this]
      exact h
    · -- `s = 1`
      have h := h3 (by omega)
      have e1 : (2 : ℝ) ^ ((2 * ((j + 1 : ℕ) : ℤ)) - 2) = 2 ^ (2 * j) := by
        rw [show (2 * ((j + 1 : ℕ) : ℤ)) - 2 = ((2 * j : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      rw [e1] at h
      rw [show d = 2 * j + 1 by omega, pow_succ]
      linarith
    · -- `1 < s ≤ k`
      have h := h2 (by omega) (by omega)
      have e1 : (2 : ℝ) ^ ((d : ℤ) - 1) = 2 ^ d / 2 := by
        rw [zpow_sub_one₀ (by norm_num), zpow_natCast]; ring
      have e2 : (2 : ℝ) ^ (((j + 1 : ℕ) : ℤ) - 2) = 2 ^ j / 2 := by
        rw [show ((j + 1 : ℕ) : ℤ) - 2 = (j : ℤ) - 1 by push_cast; ring, zpow_sub_one₀ (by norm_num),
          zpow_natCast]; ring
      rw [e1, e2] at h
      set t := j + 2 - s with ht
      have hd' : d = j + t := by omega
      have hts : j + 1 - s + 2 = t + 1 := by omega
      rw [hts]
      have hsplit : (2 : ℝ) ^ (j + t) = 2 ^ j * 2 ^ t := pow_add _ _ _
      rw [hd', hsplit] at h
      rw [hd', hsplit]
      have hx := h2pos j
      have hy := h2pos t
      have : (1 / 2 + 1 / (2 : ℝ) ^ (t + 1)) * (2 ^ j * 2 ^ t) = 2 ^ j * 2 ^ t / 2 + 2 ^ j / 2 := by
        rw [pow_succ]
        field_simp
        try ring
      rw [this]
      exact h
    · -- `s > k`
      have h := h1 (by omega)
      linarith
  -- the bound is attained
  have hatt : ∃ C : AffineSubspace (ZMod 2) (V (j + 1)), (C : Set (V (j + 1))).Nonempty ∧
      Module.finrank (ZMod 2) C.direction + s = 2 * (j + 1) ∧
      overlapFrac C (Sset (j + 1)) = overlapTableA9 (j + 1) s := by
    unfold overlapTableA9
    split_ifs with hs0 hs1 hsk
    · -- `s = 0`: the whole space
      refine ⟨⊤, top_nonempty _, by rw [finrank_top_dir, hs0, add_zero], ?_⟩
      have hS := (corollary_E_1 (j + 1) hk).2
      have hS' : ((((⊤ : AffineSubspace (ZMod 2) (V (j + 1))) : Set (V (j + 1))) ∩ Sset (j + 1)).ncard
          : ℝ) = 2 ^ (2 * (j + 1) - 1) - 2 ^ (j + 1 - 1) := by exact_mod_cast hS
      unfold overlapFrac
      rw [hS', hcard _ (top_nonempty _), finrank_top_dir]
      rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show j + 1 - 1 = j by omega]
      have hx := h2pos j
      field_simp
      ring
    · -- `s = 1`: the hyperplane `x_k = 1`
      refine ⟨prodAff ⊤ (Fline 1), prodAff_nonempty (top_nonempty _) (Fline_ne 1), ?_, ?_⟩
      · rw [prodAff_dim _ _ (top_nonempty _) (Fline_ne 1) 1 (card_Fline 1), finrank_top_dir, hs1]
        ring
      · unfold overlapFrac
        rw [hcard _ (prodAff_nonempty (top_nonempty _) (Fline_ne 1)),
          prodAff_dim _ _ (top_nonempty _) (Fline_ne 1) 1 (card_Fline 1), finrank_top_dir,
          prodAff_inter_ncard _ _ (Sset (j + 1)) _ hT_S, sum4N]
        simp only [mem_Fline]
        norm_num
        have hp := RS_partition ((⊤ : AffineSubspace (ZMod 2) (V j)) : Set (V j))
        rw [ncard_affine _ (top_nonempty _), finrank_top_dir] at hp
        simp only [AffineSubspace.top_coe, Set.univ_inter] at hp
        have hp' : (((Sset j).ncard : ℝ) + ((Rset j).ncard : ℝ)) = 2 ^ (2 * j) := by
          rw [add_comm]; exact_mod_cast hp
        rw [hp', pow_succ]
        have hx := h2pos (2 * j)
        field_simp
    · -- `1 < s ≤ k`: an `R_j`-optimal subspace tensored with `11`
      obtain ⟨T, hT, hTd, hTc⟩ := Ropt j (2 * j + 2 - s) (by omega) (by omega)
      have hne := prodAff_nonempty hT (Fpt_ne ((1 : ZMod 2), (1 : ZMod 2)))
      have hdim := prodAff_dim T _ hT (Fpt_ne ((1 : ZMod 2), (1 : ZMod 2))) 0 (card_Fpt _)
      refine ⟨prodAff T (Fpt (1, 1)), hne, by rw [hdim, hTd]; omega, ?_⟩
      unfold overlapFrac
      rw [hcard _ hne, hdim, hTd, prodAff_inter_ncard _ _ (Sset (j + 1)) _ hT_S, sum4N]
      simp only [mem_Fpt]
      norm_num
      have hTc' : (((T : Set (V j)) ∩ Rset j).ncard : ℝ) = (2 ^ (2 * j + 2 - s) + 2 ^ j) / 2 := by
        have : (2 * ((T : Set (V j)) ∩ Rset j).ncard : ℝ) = 2 ^ (2 * j + 2 - s) + 2 ^ j := by
          exact_mod_cast hTc
        linarith
      rw [hTc']
      set t := j + 2 - s with ht
      rw [show 2 * j + 2 - s = j + t by omega, show j + 1 - s + 2 = t + 1 by omega, pow_add, pow_succ]
      have hx := h2pos j
      have hy := h2pos t
      field_simp
      try ring
    · -- `s > k`: a subspace of `R_j` tensored with `11`
      obtain ⟨T, hT, hTd, hTc⟩ := Rin j (2 * j + 2 - s) (by omega)
      have hne := prodAff_nonempty hT (Fpt_ne ((1 : ZMod 2), (1 : ZMod 2)))
      have hdim := prodAff_dim T _ hT (Fpt_ne ((1 : ZMod 2), (1 : ZMod 2))) 0 (card_Fpt _)
      refine ⟨prodAff T (Fpt (1, 1)), hne, by rw [hdim, hTd]; omega, ?_⟩
      unfold overlapFrac
      rw [hcard _ hne, hdim, hTd, prodAff_inter_ncard _ _ (Sset (j + 1)) _ hT_S, sum4N]
      simp only [mem_Fpt]
      norm_num
      rw [hTc]
      have hx := h2pos (2 * j + 2 - s)
      push_cast
      try field_simp
  -- conclusion
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC, hd, he⟩ := hatt
    exact ⟨C, hC, hd, he.symm⟩
  · rintro r ⟨C, hC, hd, rfl⟩
    exact hub C hC hd
