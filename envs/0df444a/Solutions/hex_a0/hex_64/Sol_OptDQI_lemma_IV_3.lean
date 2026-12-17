-- Prove2me | solution 1 for OptDQI.lemma_IV_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:07:14.281096+00:00
-- url     : https://prove2.me/submissions/bc3c55e4-583c-4454-9026-08b4f7e2049a

import Mathlib
import Definitions.hex_7a.hex_64.Def_OptDQI_Bent
import Theorems.hex_b4.hex_1e.Thm_OptDQI_lemma_IV_1
import Theorems.hex_37.hex_dd.Thm_OptDQI_corollary_IV_1
import Theorems.hex_23.hex_0a.Thm_OptDQI_corollary_E_2
import Theorems.hex_e0.hex_2a.Thm_OptDQI_lemma_E_1
import Theorems.hex_91.hex_71.Thm_OptDQI_lemma_E_3
import Theorems.hex_08.hex_c5.Thm_OptDQI_corollary_E_1

open OptDQI

namespace IV3Aux

/-! ### Roots and suffixes -/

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

/-! ### Real powers of two -/

lemma z2 (a : ℤ) : (2 : ℝ) ^ (a + 1) = 2 * 2 ^ a := by
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]

lemma z2_nat_add (n : ℕ) (a : ℤ) : (2 : ℝ) ^ ((n : ℤ) + a) = 2 ^ n * 2 ^ a := by
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]

lemma z2_nat (n : ℕ) : (2 : ℝ) ^ (n : ℤ) = 2 ^ n := zpow_natCast _ _

lemma z2_mono {a b : ℤ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b :=
  zpow_le_zpow_right₀ (by norm_num) h

lemma z2_pos (a : ℤ) : (0 : ℝ) < 2 ^ a := zpow_pos (by norm_num) a

/-! ### The bound to be propagated -/

/-- The bounds (59)-(60) for an affine subspace of `𝔽₂^{2m}`. -/
def Good (m : ℕ) (B : AffineSubspace (ZMod 2) (V m)) : Prop :=
  ((((B : Set (V m)) ∩ Rset m).ncard : ℝ) ≤
      (2 : ℝ) ^ ((Module.finrank (ZMod 2) B.direction : ℤ) - 1) + (2 : ℝ) ^ ((m : ℤ) - 1)) ∧
    ((((B : Set (V m)) ∩ Sset m).ncard : ℝ) ≤
      (2 : ℝ) ^ ((Module.finrank (ZMod 2) B.direction : ℤ) - 1) + (2 : ℝ) ^ ((m : ℤ) - 2))

lemma finrank_V (m : ℕ) : Module.finrank (ZMod 2) (V m) = 2 * m := by
  simp [V, Module.finrank_prod, Module.finrank_fin_fun]
  ring

lemma good_of_lt (m : ℕ) (hm : 1 ≤ m) (B : AffineSubspace (ZMod 2) (V m))
    (hB : (B : Set (V m)).Nonempty) (hd : Module.finrank (ZMod 2) B.direction < m) : Good m B := by
  set d := Module.finrank (ZMod 2) B.direction with hdd
  obtain ⟨hR, hS⟩ := lemma_E_1 m d hm B hB rfl
  have hRr : ((((B : Set (V m)) ∩ Rset m).ncard : ℝ)) ≤ 2 ^ d := by exact_mod_cast hR
  have hSr : ((((B : Set (V m)) ∩ Sset m).ncard : ℝ)) ≤ 2 ^ d := by exact_mod_cast hS
  have h2d : (2 : ℝ) ^ d = 2 * 2 ^ ((d : ℤ) - 1) := by
    rw [← z2, sub_add_cancel, z2_nat]
  have hmono : (2 : ℝ) ^ ((d : ℤ) - 1) ≤ 2 ^ ((m : ℤ) - 2) := z2_mono (by omega)
  have hmono' : (2 : ℝ) ^ ((m : ℤ) - 2) ≤ 2 ^ ((m : ℤ) - 1) := z2_mono (by omega)
  constructor <;> linarith

lemma good_of_codim1 (m : ℕ) (hm : 1 ≤ m) (B : AffineSubspace (ZMod 2) (V m))
    (hB : (B : Set (V m)).Nonempty) (hd : Module.finrank (ZMod 2) B.direction + 1 = 2 * m) :
    Good m B := by
  obtain ⟨hR, hS⟩ := lemma_E_3 m hm B hB hd
  have hRr : ((((B : Set (V m)) ∩ Rset m).ncard : ℝ)) ≤ 2 ^ (2 * m - 2) + 2 ^ (m - 1) := by
    exact_mod_cast hR
  have hSr : ((((B : Set (V m)) ∩ Sset m).ncard : ℝ)) ≤ 2 ^ (2 * m - 2) := by exact_mod_cast hS
  have e1 : (2 : ℝ) ^ ((Module.finrank (ZMod 2) B.direction : ℤ) - 1) = 2 ^ (2 * m - 2) := by
    rw [← z2_nat]; congr 1; omega
  have e2 : (2 : ℝ) ^ ((m : ℤ) - 1) = 2 ^ (m - 1) := by
    rw [← z2_nat]; congr 1; omega
  have hp : (0 : ℝ) < 2 ^ ((m : ℤ) - 2) := z2_pos _
  unfold Good
  rw [e1, e2]
  constructor <;> linarith

lemma good_of_top (m : ℕ) (hm : 1 ≤ m) (B : AffineSubspace (ZMod 2) (V m))
    (hB : (B : Set (V m)).Nonempty) (hd : Module.finrank (ZMod 2) B.direction = 2 * m) :
    Good m B := by
  have htop : B = ⊤ := by
    have hdir : B.direction = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hd, finrank_V])
    exact (AffineSubspace.direction_eq_top_iff_of_nonempty hB).mp hdir
  obtain ⟨hR, hS⟩ := corollary_E_1 m hm
  subst htop
  have hRr : ((((⊤ : AffineSubspace (ZMod 2) (V m)) : Set (V m)) ∩ Rset m).ncard : ℝ) =
      2 ^ (2 * m - 1) + 2 ^ (m - 1) := by exact_mod_cast hR
  have hSr : ((((⊤ : AffineSubspace (ZMod 2) (V m)) : Set (V m)) ∩ Sset m).ncard : ℝ) =
      2 ^ (2 * m - 1) - 2 ^ (m - 1) := by exact_mod_cast hS
  have e1 : (2 : ℝ) ^ ((Module.finrank (ZMod 2) (⊤ : AffineSubspace (ZMod 2) (V m)).direction : ℤ) - 1)
      = 2 ^ (2 * m - 1) := by
    rw [hd, ← z2_nat]; congr 1; omega
  have e2 : (2 : ℝ) ^ ((m : ℤ) - 1) = 2 ^ (m - 1) := by
    rw [← z2_nat]; congr 1; omega
  have hp : (0 : ℝ) < 2 ^ ((m : ℤ) - 2) := z2_pos _
  have hp' : (0 : ℝ) < 2 ^ (m - 1) := by positivity
  unfold Good
  rw [e1, e2, hRr, hSr]
  constructor <;> linarith

lemma sum4 (g : ZMod 2 × ZMod 2 → ℝ) :
    ∑ σ, g σ = g (0, 0) + g (0, 1) + g (1, 0) + g (1, 1) := by
  rw [Fintype.sum_prod_type]
  show ∑ x : Fin 2, ∑ y : Fin 2, g (x, y) = _
  simp only [Fin.sum_univ_two]
  rw [← add_assoc]
  rfl

lemma RS_partition {m : ℕ} (X : Set (V m)) :
    (X ∩ Rset m).ncard + (X ∩ Sset m).ncard = X.ncard := by
  have h : X ∩ Sset m = X \ Rset m := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_diff]
    have : w ∈ Sset m ↔ w ∉ Rset m := by
      show ip w.1 w.2 = 1 ↔ ¬ ip w.1 w.2 = 0
      rcases zmod2_cases (ip w.1 w.2) with h | h <;> rw [h] <;> decide
    rw [this]
  rw [h]
  exact Set.ncard_inter_add_ncard_sdiff_eq_ncard X (Rset m)

lemma mk'_eq_of_sub_mem {m : ℕ} {x y : V m} {W : Submodule (ZMod 2) (V m)} (h : x - y ∈ W) :
    (AffineSubspace.mk' x W : Set (V m)) = (AffineSubspace.mk' y W : Set (V m)) := by
  ext v
  simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
  constructor
  · intro hv
    have := W.add_mem hv h
    rwa [show v - x + (x - y) = v - y by abel] at this
  · intro hv
    have := W.sub_mem hv h
    rwa [show v - y - (x - y) = v - x by abel] at this

lemma disjoint_mk' {m : ℕ} {x y : V m} {W : Submodule (ZMod 2) (V m)} (h : x - y ∉ W) :
    Disjoint (AffineSubspace.mk' x W : Set (V m)) (AffineSubspace.mk' y W : Set (V m)) := by
  rw [Set.disjoint_left]
  intro v hx hy
  simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hx hy
  apply h
  have := W.sub_mem hy hx
  rwa [show v - y - (v - x) = x - y by abel] at this

lemma neg_eq_self_V {m : ℕ} (v : V m) : -v = v := by
  have h : ∀ t : ZMod 2, -t = t := by decide
  ext i <;> simp [h]

/-- The union of two parallel cosets `p + W` and `p + d + W` is an affine subspace. -/
def span2 {m : ℕ} (p d : V m) (W : Submodule (ZMod 2) (V m)) : AffineSubspace (ZMod 2) (V m) where
  carrier := {u | ∃ τ : ZMod 2, u - p - τ • d ∈ W}
  smul_vsub_vadd_mem' t u₁ u₂ u₃ h₁ h₂ h₃ := by
    obtain ⟨τ₁, h₁W⟩ := h₁
    obtain ⟨τ₂, h₂W⟩ := h₂
    obtain ⟨τ₃, h₃W⟩ := h₃
    rcases zmod2_cases t with rfl | rfl
    · simp only [zero_smul, vsub_eq_sub, vadd_eq_add, zero_add]
      exact ⟨τ₃, h₃W⟩
    · simp only [one_smul, vsub_eq_sub, vadd_eq_add]
      refine ⟨τ₁ - τ₂ + τ₃, ?_⟩
      have he : u₁ - u₂ + u₃ - p - (τ₁ - τ₂ + τ₃) • d =
          (u₁ - p - τ₁ • d) - (u₂ - p - τ₂ • d) + (u₃ - p - τ₃ • d) := by
        rw [add_smul, sub_smul]; abel
      rw [he]
      exact W.add_mem (W.sub_mem h₁W h₂W) h₃W

lemma mem_span2 {m : ℕ} {p d : V m} {W : Submodule (ZMod 2) (V m)} {u : V m} :
    u ∈ (span2 p d W : Set (V m)) ↔ u ∈ (AffineSubspace.mk' p W : Set (V m)) ∨
      u ∈ (AffineSubspace.mk' (p + d) W : Set (V m)) := by
  show (∃ τ : ZMod 2, u - p - τ • d ∈ W) ↔ _
  simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
  constructor
  · rintro ⟨τ, h⟩
    rcases zmod2_cases τ with rfl | rfl
    · left; simpa using h
    · right; rw [one_smul] at h; rwa [show u - (p + d) = u - p - d by abel]
  · rintro (h | h)
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by rw [one_smul]; rwa [show u - p - d = u - (p + d) by abel]⟩

lemma span2_inter_ncard {m : ℕ} (p d : V m) (W : Submodule (ZMod 2) (V m)) (hd : d ∉ W)
    (T : Set (V m)) :
    ((span2 p d W : Set (V m)) ∩ T).ncard =
      ((AffineSubspace.mk' p W : Set (V m)) ∩ T).ncard +
        ((AffineSubspace.mk' (p + d) W : Set (V m)) ∩ T).ncard := by
  have hU : (span2 p d W : Set (V m)) ∩ T =
      ((AffineSubspace.mk' p W : Set (V m)) ∩ T) ∪ ((AffineSubspace.mk' (p + d) W : Set (V m)) ∩ T) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_union, mem_span2]
    tauto
  rw [hU]
  have hdisj : Disjoint (AffineSubspace.mk' p W : Set (V m)) (AffineSubspace.mk' (p + d) W : Set (V m)) := by
    apply disjoint_mk'
    rw [show p - (p + d) = -d by abel, neg_eq_self_V]
    exact hd
  exact Set.ncard_union_eq (Disjoint.mono Set.inter_subset_left Set.inter_subset_left hdisj)
    (Set.toFinite _) (Set.toFinite _)

lemma span2_dim {m : ℕ} (p d : V m) (W : Submodule (ZMod 2) (V m)) (hd : d ∉ W) :
    Module.finrank (ZMod 2) (span2 p d W).direction = Module.finrank (ZMod 2) W + 1 := by
  have hne : (span2 p d W : Set (V m)).Nonempty :=
    ⟨p, mem_span2.mpr (Or.inl (AffineSubspace.self_mem_mk' _ _))⟩
  have h1 := ncard_affine (span2 p d W) hne
  have h2 := span2_inter_ncard p d W hd Set.univ
  simp only [Set.inter_univ] at h2
  rw [ncard_affine _ (AffineSubspace.mk'_nonempty _ _), ncard_affine _ (AffineSubspace.mk'_nonempty _ _),
    AffineSubspace.direction_mk', AffineSubspace.direction_mk'] at h2
  rw [h2, ← two_mul, ← pow_succ'] at h1
  exact (Nat.pow_right_injective (le_refl 2) h1).symm

/-- In `𝔽₂²` (`m = 1`), `S₁` has a single point. -/
lemma S1_unique (x y : V 1) (hx : x ∈ Sset 1) (hy : y ∈ Sset 1) : x = y := by
  have key : ∀ a b : ZMod 2, a * b = 1 → a = 1 ∧ b = 1 := by decide
  simp only [Sset, ip, Set.mem_setOf_eq, Fin.sum_univ_one] at hx hy
  obtain ⟨hx1, hx2⟩ := key _ _ hx
  obtain ⟨hy1, hy2⟩ := key _ _ hy
  ext i
  · fin_cases i; simp [hx1, hy1]
  · fin_cases i; simp [hx2, hy2]


lemma self_add_V {m : ℕ} (v : V m) : v + v = 0 := by
  have h : ∀ t : ZMod 2, t + t = 0 := by decide
  ext i <;> simp [h]

lemma four_disjoint {m : ℕ} (a b c : V m) (W : Submodule (ZMod 2) (V m)) (hb : b ∉ W) (hc : c ∉ W)
    (hbc : b + c ∉ W) :
    Pairwise fun i j : Fin 4 =>
      Disjoint (![AffineSubspace.mk' a W, AffineSubspace.mk' (a + b) W, AffineSubspace.mk' (a + c) W,
          AffineSubspace.mk' (a + b + c) W] i : Set (V m))
        (![AffineSubspace.mk' a W, AffineSubspace.mk' (a + b) W, AffineSubspace.mk' (a + c) W,
          AffineSubspace.mk' (a + b + c) W] j : Set (V m)) := by
  have hcb : c - b ∉ W := by
    intro h
    apply hbc
    have h2 := W.add_mem h (show b + b ∈ W by rw [self_add_V]; exact W.zero_mem)
    rwa [show c - b + (b + b) = b + c by abel] at h2
  have neg : ∀ {v : V m}, v ∉ W → -v ∉ W := fun hv h => hv (by simpa using W.neg_mem h)
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;>
    first
      | exact absurd rfl hij
      | apply disjoint_mk'
  · rw [show a - (a + b) = -b by abel]; exact neg hb
  · rw [show a - (a + c) = -c by abel]; exact neg hc
  · rw [show a - (a + b + c) = -(b + c) by abel]; exact neg hbc
  · rw [show a + b - a = b by abel]; exact hb
  · rw [show a + b - (a + c) = -(c - b) by abel]; exact neg hcb
  · rw [show a + b - (a + b + c) = -c by abel]; exact neg hc
  · rw [show a + c - a = c by abel]; exact hc
  · rw [show a + c - (a + b) = c - b by abel]; exact hcb
  · rw [show a + c - (a + b + c) = -b by abel]; exact neg hb
  · rw [show a + b + c - a = b + c by abel]; exact hbc
  · rw [show a + b + c - (a + b) = c by abel]; exact hc
  · rw [show a + b + c - (a + c) = b by abel]; exact hb

/-- The inductive step: `k = j + 1` and `k ≤ d < 2k - 1`. -/
lemma good_step (j : ℕ) (hj : 1 ≤ j)
    (IH : ∀ B : AffineSubspace (ZMod 2) (V j), (B : Set (V j)).Nonempty → Good j B)
    (A : AffineSubspace (ZMod 2) (V (j + 1))) (hA : (A : Set (V (j + 1))).Nonempty)
    (hkd : j + 1 ≤ Module.finrank (ZMod 2) A.direction)
    (hd2 : Module.finrank (ZMod 2) A.direction + 1 < 2 * (j + 1)) :
    Good (j + 1) A := by
  classical
  set d := Module.finrank (ZMod 2) A.direction with hdd
  obtain ⟨-, -, -, -, F', hF', W', hdimW, hA'⟩ := lemma_IV_1 j d hj hkd A hA rfl
  choose! hsub u hu using hA'
  set e := Module.finrank (ZMod 2) W' with he
  set f := Module.finrank (ZMod 2) F'.direction with hf
  set F := pi1 '' (A : Set (V (j + 1))) with hFdef
  set B : ZMod 2 × ZMod 2 → AffineSubspace (ZMod 2) (V j) := fun σ => AffineSubspace.mk' (u σ) W'
    with hBdef
  have hBcoe : ∀ σ ∈ F, aPrime (A : Set (V (j + 1))) σ = (B σ : Set (V j)) := fun σ hσ => by
    rw [hu σ hσ, hBdef, coe_mk'_eq]
  have hBempty : ∀ σ ∉ F, aPrime (A : Set (V (j + 1))) σ = ∅ := by
    intro σ hσ
    ext r
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨w, ⟨hwA, hwσ⟩, -⟩
    exact hσ ⟨w, hwA, hwσ⟩
  have hBdim : ∀ σ, Module.finrank (ZMod 2) (B σ).direction = e := fun σ => by
    rw [hBdef, AffineSubspace.direction_mk']
  have hBne : ∀ σ, ((B σ : Set (V j))).Nonempty := fun σ => AffineSubspace.mk'_nonempty _ _
  -- real-valued counts on the four translates
  set NR : ZMod 2 × ZMod 2 → ℝ := fun σ => (((B σ : Set (V j)) ∩ Rset j).ncard : ℝ) with hNR
  set NS : ZMod 2 × ZMod 2 → ℝ := fun σ => (((B σ : Set (V j)) ∩ Sset j).ncard : ℝ) with hNS
  have hNRS : ∀ σ, NR σ + NS σ = 2 ^ e := by
    intro σ
    have h1 := RS_partition (B σ : Set (V j))
    rw [ncard_affine _ (hBne σ), hBdim σ] at h1
    simp only [hNR, hNS]
    exact_mod_cast h1
  have hGR : ∀ σ, NR σ ≤ 2 ^ ((e : ℤ) - 1) + 2 ^ ((j : ℤ) - 1) := by
    intro σ
    have := (IH (B σ) (hBne σ)).1
    rw [hBdim σ] at this
    exact this
  have hGS : ∀ σ, NS σ ≤ 2 ^ ((e : ℤ) - 1) + 2 ^ ((j : ℤ) - 2) := by
    intro σ
    have := (IH (B σ) (hBne σ)).2
    rw [hBdim σ] at this
    exact this
  have hj21 : (2 : ℝ) ^ ((j : ℤ) - 2) ≤ 2 ^ ((j : ℤ) - 1) := z2_mono (by omega)
  have hGS' : ∀ σ, NS σ ≤ 2 ^ ((e : ℤ) - 1) + 2 ^ ((j : ℤ) - 1) := fun σ => (hGS σ).trans (by linarith)
  -- the splittings
  set i11 : ZMod 2 × ZMod 2 := ((1 : ZMod 2), (1 : ZMod 2)) with hi11
  have hsplitR : ((((A : Set (V (j + 1))) ∩ Rset (j + 1)).ncard : ℝ)) =
      ∑ σ, (if σ ∈ F then (if σ = i11 then NS σ else NR σ) else 0) := by
    rw [ncard_inter_split (A : Set (V (j + 1))) (Rset (j + 1))
      (fun σ => if σ = i11 then Sset j else Rset j)
      (fun r σ => by rw [memR_iff, pi0_tensor, pi1_tensor]; split_ifs <;> rfl)]
    push_cast
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    by_cases hσ : σ ∈ F
    · rw [if_pos hσ, hBcoe σ hσ]
      split_ifs <;> rfl
    · rw [if_neg hσ, hBempty σ hσ, Set.empty_inter, Set.ncard_empty, Nat.cast_zero]
  have hsplitS : ((((A : Set (V (j + 1))) ∩ Sset (j + 1)).ncard : ℝ)) =
      ∑ σ, (if σ ∈ F then (if σ = i11 then NR σ else NS σ) else 0) := by
    rw [ncard_inter_split (A : Set (V (j + 1))) (Sset (j + 1))
      (fun σ => if σ = i11 then Rset j else Sset j)
      (fun r σ => by rw [memS_iff, pi0_tensor, pi1_tensor]; split_ifs <;> rfl)]
    push_cast
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    by_cases hσ : σ ∈ F
    · rw [if_pos hσ, hBcoe σ hσ]
      split_ifs <;> rfl
    · rw [if_neg hσ, hBempty σ hσ, Set.empty_inter, Set.ncard_empty, Nat.cast_zero]
  -- the number of suffixes
  have hFne : (F' : Set (ZMod 2 × ZMod 2)).Nonempty := by
    rw [hF']; exact hA.image _
  have hFcard : (∑ σ : ZMod 2 × ZMod 2, (if σ ∈ F then (1 : ℝ) else 0)) = 2 ^ f := by
    have h1 : (F' : Set (ZMod 2 × ZMod 2)).ncard = 2 ^ f := ncard_affine' F' hFne
    rw [hF', ncard_eq_sum] at h1
    exact_mod_cast h1
  rw [sum4] at hFcard
  have hind : ∀ σ : ZMod 2 × ZMod 2, (if σ ∈ F then (1 : ℝ) else 0) ≤ 1 := fun σ => by
    split_ifs <;> norm_num
  have hind0 : ∀ σ : ZMod 2 × ZMod 2, (0 : ℝ) ≤ (if σ ∈ F then (1 : ℝ) else 0) := fun σ => by
    split_ifs <;> norm_num
  have hf2 : f ≤ 2 := by
    by_contra h
    have : (2 : ℝ) ^ 3 ≤ 2 ^ f := pow_le_pow_right₀ (by norm_num) (by omega)
    have := hind (0, 0); have := hind (0, 1); have := hind (1, 0); have := hind (1, 1)
    linarith
  -- powers of two
  set Pe : ℝ := 2 ^ ((e : ℤ) - 1) with hPe
  set Pj1 : ℝ := 2 ^ ((j : ℤ) - 1) with hPj1
  set Pj2 : ℝ := 2 ^ ((j : ℤ) - 2) with hPj2
  have hPj12 : Pj1 = 2 * Pj2 := by
    rw [hPj1, hPj2, ← z2]; congr 1; ring
  have hPe2 : (2 : ℝ) ^ e = 2 * Pe := by
    rw [hPe, ← z2, sub_add_cancel, z2_nat]
  have hTd : (2 : ℝ) ^ ((d : ℤ) - 1) = 2 ^ f * Pe := by
    rw [hPe, ← z2_nat_add, ← hdimW]; congr 1; push_cast; ring
  have hTk1 : (2 : ℝ) ^ (((j + 1 : ℕ) : ℤ) - 1) = 2 * Pj1 := by
    rw [hPj1, ← z2]; congr 1; push_cast; ring
  have hTk2 : (2 : ℝ) ^ (((j + 1 : ℕ) : ℤ) - 2) = Pj1 := by
    rw [hPj1]; congr 1; push_cast; ring
  have hPepos : 0 < Pe := z2_pos _
  have hPj2pos : 0 < Pj2 := z2_pos _
  -- uniform bound through the number of suffixes
  have hunif : ∀ (g : ZMod 2 × ZMod 2 → ℝ) (M : ℝ), (∀ σ, g σ ≤ M) → 0 ≤ M →
      ∑ σ, (if σ ∈ F then g σ else 0) ≤ 2 ^ f * M := by
    intro g M hg hM
    calc ∑ σ, (if σ ∈ F then g σ else 0) ≤ ∑ σ, (if σ ∈ F then (1 : ℝ) else 0) * M := by
          refine Finset.sum_le_sum (fun σ _ => ?_)
          split_ifs
          · rw [one_mul]; exact hg σ
          · rw [zero_mul]
      _ = (∑ σ, (if σ ∈ F then (1 : ℝ) else 0)) * M := by rw [Finset.sum_mul]
      _ = 2 ^ f * M := by rw [sum4, hFcard]
  have hRle : ∀ σ, (if σ = i11 then NS σ else NR σ) ≤ Pe + Pj1 := fun σ => by
    split_ifs
    · exact hGS' σ
    · exact hGR σ
  have hSle : ∀ σ, (if σ = i11 then NR σ else NS σ) ≤ Pe + Pj1 := fun σ => by
    split_ifs
    · exact hGR σ
    · exact hGS' σ
  -- the inductive hypothesis in the form needed by Corollaries IV.1 and E.2
  have hBcor : ∀ B' : AffineSubspace (ZMod 2) (V (j + 1 - 1)), (B' : Set (V (j + 1 - 1))).Nonempty →
      ((((B' : Set (V (j + 1 - 1))) ∩ Sset (j + 1 - 1)).ncard : ℝ) ≤
        (2 : ℝ) ^ ((Module.finrank (ZMod 2) B'.direction : ℤ) - 1) + (2 : ℝ) ^ (((j + 1 : ℕ) : ℤ) - 3)) := by
    intro B' hB'
    have := (IH B' hB').2
    have h3 : (((j + 1 : ℕ) : ℤ) - 3) = (j : ℤ) - 2 := by push_cast; ring
    rw [h3]
    exact this
  unfold Good
  rw [hsplitR, hsplitS, hTk1, hTk2, hTd]
  interval_cases f
  · -- `dim F = 0`
    have hR := hunif _ _ hRle (by positivity)
    have hS := hunif _ _ hSle (by positivity)
    norm_num at hR hS ⊢
    constructor <;> linarith
  · -- `dim F = 1`
    have hR := hunif _ _ hRle (by positivity)
    norm_num at hR ⊢
    refine ⟨by linarith, ?_⟩
    by_cases h11 : i11 ∈ F
    · -- the suffix `11` and exactly one other suffix
      have he1 : 1 ≤ e := by omega
      have hcor := fun (σ₀ : ZMod 2 × ZMod 2) => corollary_IV_1 e (j + 1) he1 (by omega)
        (fun B' hB' _ => hBcor B' hB') (u i11) (u σ₀) W' rfl
      have hcor' : ∀ σ₀, NR i11 + NS σ₀ ≤ 2 * Pe + Pj1 := by
        intro σ₀
        have := hcor σ₀
        rw [hTk2, hPe2] at this
        exact this
      rw [sum4]
      have hK : ∀ σ : ZMod 2 × ZMod 2, σ ≠ i11 →
          (if σ ∈ F then (if σ = i11 then NR σ else NS σ) else 0) ≤
            (if σ ∈ F then (1 : ℝ) else 0) * (2 * Pe + Pj1 - NR i11) := by
        intro σ hσ11
        rw [if_neg hσ11]
        split_ifs
        · have := hcor' σ; linarith
        · simp
      have h00 := hK (0, 0) (by rw [hi11]; decide)
      have h01 := hK (0, 1) (by rw [hi11]; decide)
      have h10 := hK (1, 0) (by rw [hi11]; decide)
      have h11' : (if ((1 : ZMod 2), (1 : ZMod 2)) ∈ F then
          (if ((1 : ZMod 2), (1 : ZMod 2)) = i11 then NR ((1 : ZMod 2), (1 : ZMod 2))
            else NS ((1 : ZMod 2), (1 : ZMod 2))) else 0) = NR i11 := by
        rw [← hi11, if_pos h11, if_pos rfl]
      have hc : (if ((1 : ZMod 2), (1 : ZMod 2)) ∈ F then (1 : ℝ) else 0) = 1 := by
        rw [← hi11, if_pos h11]
      rw [hc] at hFcard
      have hsum3 : ((if ((0 : ZMod 2), (0 : ZMod 2)) ∈ F then (1 : ℝ) else 0) * (2 * Pe + Pj1 - NR i11)) +
          ((if ((0 : ZMod 2), (1 : ZMod 2)) ∈ F then (1 : ℝ) else 0) * (2 * Pe + Pj1 - NR i11)) +
          ((if ((1 : ZMod 2), (0 : ZMod 2)) ∈ F then (1 : ℝ) else 0) * (2 * Pe + Pj1 - NR i11)) =
            2 * Pe + Pj1 - NR i11 := by
        rw [← add_mul, ← add_mul]
        have : (if ((0 : ZMod 2), (0 : ZMod 2)) ∈ F then (1 : ℝ) else 0) +
            (if ((0 : ZMod 2), (1 : ZMod 2)) ∈ F then (1 : ℝ) else 0) +
            (if ((1 : ZMod 2), (0 : ZMod 2)) ∈ F then (1 : ℝ) else 0) = 1 := by
          norm_num at hFcard; linarith
        rw [this, one_mul]
      rw [h11']
      linarith
    · -- no `11`: all suffixes count `S`
      have hSle' : ∀ σ, (if σ ∈ F then (if σ = i11 then NR σ else NS σ) else 0) ≤
          (if σ ∈ F then NS σ else 0) := by
        intro σ
        by_cases hσ : σ ∈ F
        · rw [if_pos hσ, if_pos hσ, if_neg (fun (h : σ = i11) => h11 (h ▸ hσ))]
        · rw [if_neg hσ, if_neg hσ]
      have h1 := Finset.sum_le_sum (fun σ (_ : σ ∈ Finset.univ) => hSle' σ)
      have h2 := hunif NS (Pe + Pj2) hGS (by positivity)
      norm_num at h2
      linarith
  · -- `dim F = 2`: all four suffixes occur
    have hall : ∀ σ : ZMod 2 × ZMod 2, σ ∈ F := by
      have h4 := hFcard
      norm_num at h4
      intro σ
      by_contra hσ
      have : (if σ ∈ F then (1 : ℝ) else 0) = 0 := if_neg hσ
      have := hind (0, 0); have := hind (0, 1); have := hind (1, 0); have := hind (1, 1)
      rcases σ with ⟨a, b⟩
      rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> linarith
    rw [sum4, sum4]
    simp only [hall, if_true, hi11]
    norm_num
    -- the affine relation between the four translation vectors
    have hpt : ∀ σ : ZMod 2 × ZMod 2, ∃ w ∈ (A : Set (V (j + 1))), pi1 w = σ ∧ pi0 w - u σ ∈ W' := by
      intro σ
      obtain ⟨w, hwA, hwσ⟩ := hall σ
      refine ⟨w, hwA, hwσ, ?_⟩
      have hmem : pi0 w ∈ aPrime (A : Set (V (j + 1))) σ := ⟨w, ⟨hwA, hwσ⟩, rfl⟩
      rw [hu σ (hall σ)] at hmem
      obtain ⟨x, hx, hxe⟩ := hmem
      rw [← hxe]
      simpa using hx
    obtain ⟨w00, hw00A, hw00σ, hw00W⟩ := hpt (0, 0)
    obtain ⟨w01, hw01A, hw01σ, hw01W⟩ := hpt (0, 1)
    obtain ⟨w10, hw10A, hw10σ, hw10W⟩ := hpt (1, 0)
    have hw11 : w01 - w00 + w10 ∈ (A : Set (V (j + 1))) := by
      have := A.smul_vsub_vadd_mem (1 : ZMod 2) hw01A hw00A hw10A
      simpa [vsub_eq_sub, vadd_eq_add] using this
    have hw11σ : pi1 (w01 - w00 + w10) = ((1 : ZMod 2), (1 : ZMod 2)) := by
      show pi1 w01 - pi1 w00 + pi1 w10 = _
      rw [hw01σ, hw00σ, hw10σ]; decide
    have hw11W : pi0 (w01 - w00 + w10) - u (1, 1) ∈ W' := by
      have hmem : pi0 (w01 - w00 + w10) ∈ aPrime (A : Set (V (j + 1))) (1, 1) :=
        ⟨_, ⟨hw11, hw11σ⟩, rfl⟩
      rw [hu (1, 1) (hall _)] at hmem
      obtain ⟨x, hx, hxe⟩ := hmem
      rw [← hxe]
      simpa using hx
    have hrel : u (1, 1) - u (1, 0) - u (0, 1) + u (0, 0) ∈ W' := by
      have h := W'.sub_mem (W'.add_mem (W'.sub_mem hw01W hw00W) hw10W) hw11W
      have e1 : pi0 (w01 - w00 + w10) = pi0 w01 - pi0 w00 + pi0 w10 := rfl
      rw [e1] at h
      convert h using 1
      abel
    -- equal translates have equal counts
    have hNReq : ∀ σ τ, u σ - u τ ∈ W' → NR σ = NR τ := fun σ τ h => by
      simp only [hNR, hBdef, mk'_eq_of_sub_mem h]
    have hNSeq : ∀ σ τ, u σ - u τ ∈ W' → NS σ = NS τ := fun σ τ h => by
      simp only [hNS, hBdef, mk'_eq_of_sub_mem h]
    have hNRS' := hNRS
    simp only [hPe2] at hNRS'
    have hNR0 : ∀ σ, 0 ≤ NR σ := fun σ => by simp only [hNR]; positivity
    have hNS0 : ∀ σ, 0 ≤ NS σ := fun σ => by simp only [hNS]; positivity
    by_cases hδ1 : u (0, 1) - u (0, 0) ∈ W'
    · -- `A'₀₀ = A'₀₁` and `A'₁₀ = A'₁₁`
      have h2 : u (1, 1) - u (1, 0) ∈ W' := by
        have := W'.add_mem hrel hδ1
        convert this using 1; abel
      rw [hNReq _ _ hδ1, hNSeq _ _ hδ1, hNSeq _ _ h2, hNReq _ _ h2]
      have := hNRS' (1, 0); have := hGR (0, 0); have := hGS (0, 0)
      constructor <;> linarith
    by_cases hδ2 : u (1, 0) - u (0, 0) ∈ W'
    · -- `A'₀₀ = A'₁₀` and `A'₀₁ = A'₁₁`
      have h2 : u (1, 1) - u (0, 1) ∈ W' := by
        have := W'.add_mem hrel hδ2
        convert this using 1; abel
      rw [hNReq _ _ hδ2, hNSeq _ _ hδ2, hNSeq _ _ h2, hNReq _ _ h2]
      have := hNRS' (0, 1); have := hGR (0, 0); have := hGS (0, 0)
      constructor <;> linarith
    by_cases hδ3 : u (1, 1) - u (0, 0) ∈ W'
    · -- `A'₀₀ = A'₁₁` and `A'₀₁ = A'₁₀`
      have h2 : u (1, 0) - u (0, 1) ∈ W' := by
        have h0 : (u (0, 1) - u (0, 0)) + (u (0, 1) - u (0, 0)) = 0 := self_add_V _
        have := W'.sub_mem (W'.sub_mem hδ3 hrel) (show (u (0, 1) - u (0, 0)) + (u (0, 1) - u (0, 0)) ∈ W'
          by rw [h0]; exact W'.zero_mem)
        convert this using 1; abel
      rw [hNSeq _ _ hδ3, hNReq _ _ hδ3, hNReq _ _ h2, hNSeq _ _ h2]
      have := hNRS' (0, 0); have := hGR (0, 1); have := hGS (0, 1)
      constructor <;> linarith
    -- all four translates are distinct
    have hbc : (u (0, 1) - u (0, 0)) + (u (1, 0) - u (0, 0)) ∉ W' := by
      intro h
      apply hδ3
      have := W'.add_mem h hrel
      convert this using 1; abel
    constructor
    · -- the bound on `|A ∩ R_k|`
      by_cases hdk : d = j + 1
      · have hej : e + 1 = j := by omega
        have hPj1e : Pj1 = 2 * Pe := by
          rw [hPj1, hPe, ← z2]; congr 1; push_cast; omega
        have := hNRS' (0, 0); have := hNRS' (0, 1); have := hNRS' (1, 0); have := hNRS' (1, 1)
        have := hNS0 (0, 0); have := hNS0 (0, 1); have := hNS0 (1, 0); have := hNR0 (1, 1)
        linarith
      · have he1 : 1 ≤ e := by omega
        have hM := span2_inter_ncard (u (0, 0)) (u (0, 1) - u (0, 0)) W' hδ1 (Rset j)
        rw [show u (0, 0) + (u (0, 1) - u (0, 0)) = u (0, 1) by abel] at hM
        have hMdim := span2_dim (u (0, 0)) (u (0, 1) - u (0, 0)) W' hδ1
        have hMne : ((span2 (u (0, 0)) (u (0, 1) - u (0, 0)) W' : AffineSubspace (ZMod 2) (V j)) :
            Set (V j)).Nonempty := ⟨u (0, 0), mem_span2.mpr (Or.inl (AffineSubspace.self_mem_mk' _ _))⟩
        have hMgood := (IH _ hMne).1
        rw [hMdim, ← he, hM] at hMgood
        have hcor := corollary_IV_1 e (j + 1) he1 (by omega) (fun B' hB' _ => hBcor B' hB')
          (u (1, 0)) (u (1, 1)) W' rfl
        rw [hTk2, hPe2] at hcor
        have hz : (2 : ℝ) ^ (((e + 1 : ℕ) : ℤ) - 1) = 2 * Pe := by
          rw [show ((e + 1 : ℕ) : ℤ) - 1 = (e : ℤ) by push_cast; ring, z2_nat, hPe2]
        rw [hz, Nat.cast_add] at hMgood
        have e1 : NR (0, 0) + NR (0, 1) ≤ 2 * Pe + Pj1 := hMgood
        have e2 : NR (1, 0) + NS (1, 1) ≤ 2 * Pe + Pj1 := hcor
        linarith
    · -- the bound on `|A ∩ S_k|`
      by_cases he0 : e = 0
      · -- `d = 2`, `k = 2`: the four translates are distinct points of `𝔽₂²`
        have hj1 : j = 1 := by omega
        subst hj1
        have hW0 : W' = ⊥ := by
          rw [← Submodule.finrank_eq_zero]; exact he0.symm ▸ he.symm
        have hpt1 : ∀ σ, ((B σ : Set (V 1))) = {u σ} := by
          intro σ
          ext v
          simp only [hBdef, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, hW0,
            Submodule.mem_bot, sub_eq_zero, Set.mem_singleton_iff]
        have hPe0' : Pe = 1 / 2 := by
          rw [hPe, he0]; norm_num
        have hNRS1 : ∀ σ, NR σ + NS σ = 1 := fun σ => by rw [hNRS' σ, hPe0']; norm_num
        have hNSle : ∀ σ, NS σ ≤ 1 := fun σ => by
          have := hNRS1 σ; have := hNR0 σ; linarith
        have hNRle : ∀ σ, NR σ ≤ 1 := fun σ => by
          have := hNRS1 σ; have := hNS0 σ; linarith
        have h01 : NS (0, 0) + NS (0, 1) ≤ 1 := by
          have hval : ∀ σ, NS σ = if u σ ∈ Sset 1 then 1 else 0 := by
            intro σ
            simp only [hNS, hpt1]
            split_ifs with h
            · rw [Set.singleton_inter_of_mem h, Set.ncard_singleton]; norm_num
            · rw [Set.singleton_inter_of_notMem h, Set.ncard_empty]; norm_num
          rw [hval, hval]
          by_cases ha : u (0, 0) ∈ Sset 1 <;> by_cases hb : u (0, 1) ∈ Sset 1
          · exfalso
            apply hδ1
            rw [S1_unique _ _ hb ha, sub_self]
            exact W'.zero_mem
          all_goals simp [ha, hb]
        have hPe0 : Pe = 1 / 2 := by
          rw [hPe, he0]; norm_num
        have hPj1v : Pj1 = 1 := by rw [hPj1]; norm_num
        have := hNSle (1, 0); have := hNRle (1, 1)
        rw [hPe0, hPj1v]
        linarith
      · have he1 : 1 ≤ e := by omega
        have hdisj := four_disjoint (u (0, 0)) (u (0, 1) - u (0, 0)) (u (1, 0) - u (0, 0)) W' hδ1 hδ2 hbc
        have hcor := corollary_E_2 e (j + 1) he1 (by omega) (fun B' hB' _ => hBcor B' hB')
          (u (0, 0)) (u (0, 1) - u (0, 0)) (u (1, 0) - u (0, 0)) W' rfl hdisj
        rw [show u (0, 0) + (u (0, 1) - u (0, 0)) = u (0, 1) by abel,
          show u (0, 0) + (u (1, 0) - u (0, 0)) = u (1, 0) by abel] at hcor
        have h11 : u (0, 1) + (u (1, 0) - u (0, 0)) - u (1, 1) ∈ W' := by
          have := W'.neg_mem hrel
          convert this using 1; abel
        rw [show u (0, 1) + (u (1, 0) - u (0, 0)) = u (0, 1) + (u (1, 0) - u (0, 0)) from rfl,
          mk'_eq_of_sub_mem h11, hTk2, pow_succ, hPe2] at hcor
        have : NS (0, 0) + NS (0, 1) + NS (1, 0) + NR (1, 1) ≤ 2 * Pe * 2 + Pj1 := by
          simp only [hNS, hNR, hBdef]; exact hcor
        linarith

lemma good_all : ∀ m : ℕ, 1 ≤ m → ∀ B : AffineSubspace (ZMod 2) (V m),
    (B : Set (V m)).Nonempty → Good m B := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro B hB
    have hd : Module.finrank (ZMod 2) B.direction ≤ 2 * 1 := by
      have := Submodule.finrank_le B.direction; rwa [finrank_V] at this
    rcases (show Module.finrank (ZMod 2) B.direction < 1 ∨
        Module.finrank (ZMod 2) B.direction + 1 = 2 * 1 ∨
        Module.finrank (ZMod 2) B.direction = 2 * 1 by omega) with h | h | h
    · exact good_of_lt 1 le_rfl B hB h
    · exact good_of_codim1 1 le_rfl B hB h
    · exact good_of_top 1 le_rfl B hB h
  | succ j hj IH =>
    intro B hB
    have hd : Module.finrank (ZMod 2) B.direction ≤ 2 * (j + 1) := by
      have := Submodule.finrank_le B.direction; rwa [finrank_V] at this
    by_cases h1 : Module.finrank (ZMod 2) B.direction < j + 1
    · exact good_of_lt (j + 1) (by omega) B hB h1
    by_cases h2 : Module.finrank (ZMod 2) B.direction + 1 = 2 * (j + 1)
    · exact good_of_codim1 _ (by omega) B hB h2
    by_cases h3 : Module.finrank (ZMod 2) B.direction = 2 * (j + 1)
    · exact good_of_top _ (by omega) B hB h3
    exact good_step j hj IH B hB (by omega) (by omega)

end IV3Aux

open IV3Aux in
theorem solution (k d : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d) (A : AffineSubspace (ZMod 2) (V k))
    (hA : (A : Set (V k)).Nonempty) (hdim : Module.finrank (ZMod 2) A.direction = d)
    (hkd : k ≤ d) (hd2 : d + 1 < 2 * k) :
    ((((A : Set (V k)) ∩ Rset k).ncard : ℝ) ≤ (2 : ℝ) ^ ((d : ℤ) - 1) + (2 : ℝ) ^ ((k : ℤ) - 1)) ∧
      ((((A : Set (V k)) ∩ Sset k).ncard : ℝ) ≤ (2 : ℝ) ^ ((d : ℤ) - 1) + (2 : ℝ) ^ ((k : ℤ) - 2)) := by
  have h := good_all k hk A hA
  unfold Good at h
  rw [hdim] at h
  exact h
