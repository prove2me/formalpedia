-- Prove2me | solution 1 for BBAbelianDecomp.lemma_4_14
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:27:10.541554+00:00
-- url     : https://prove2.me/submissions/dba99c73-7114-48da-ac8e-ebf807e04a66

import Mathlib
import Definitions.hex_b7.hex_96.Def_BBAbelianDecomp_Character

open BBAbelianDecomp

namespace P2M_b9e708d9

open Classical

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma char_sum (χ : AddChar G ℂ) {ι : Type*} (s : Finset ι) (f : ι → G) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- `U = {x : M • x ∈ K}` -/
def U (M : ℕ) (K : AddSubgroup G) : AddSubgroup G := K.comap (nsmulAddMonoidHom M)

lemma mem_U {M : ℕ} {K : AddSubgroup G} {x : G} : x ∈ U M K ↔ M • x ∈ K := Iff.rfl

lemma char_wd {M : ℕ} {K : AddSubgroup G} {χ : AddChar G ℂ} (hχ : ∀ x, M • x ∈ K → χ x = 1)
    {x x' : G} (h : M • x = M • x') : χ x = χ x' := by
  have h1 : M • (x - x') ∈ K := by rw [smul_sub, h, sub_self]; exact K.zero_mem
  calc χ x = χ ((x - x') + x') := by rw [sub_add_cancel]
    _ = χ (x - x') * χ x' := AddChar.map_add_eq_mul _ _ _
    _ = χ x' := by rw [hχ _ h1, one_mul]

lemma mem_charA_iff {M : ℕ} {K : AddSubgroup G} (χ : AddChar G ℂ) :
    χ ∈ charA M K ↔ ∀ x, M • x ∈ K → χ x = 1 := by
  constructor
  · rintro ⟨ψ, hψK, hψ⟩ x hx
    rw [hψ x]
    exact hψK _ hx
  · intro hχ
    have hc : ∀ y : multSub G M, ∃ x : G, M • x = (y : G) := fun y => by
      obtain ⟨x, hx⟩ := AddMonoidHom.mem_range.1 y.2
      exact ⟨x, hx⟩
    let ψ : AddChar (multSub G M) ℂ :=
      { toFun := fun y => χ (hc y).choose
        map_zero_eq_one' := by
          have h0 := (hc 0).choose_spec
          rw [char_wd hχ (x' := 0) (by rw [h0, smul_zero]; rfl)]
          exact AddChar.map_zero_eq_one χ
        map_add_eq_mul' := by
          intro a b
          rw [← AddChar.map_add_eq_mul]
          apply char_wd hχ
          rw [smul_add, (hc a).choose_spec, (hc b).choose_spec, (hc (a+b)).choose_spec]
          rfl }
    refine ⟨ψ, ?_, ?_⟩
    · intro y hy
      show χ (hc y).choose = 1
      exact hχ _ (by rw [(hc y).choose_spec]; exact hy)
    · intro g
      show χ g = χ (hc _).choose
      apply char_wd hχ
      rw [(hc _).choose_spec]

lemma charA_mul {M : ℕ} {K : AddSubgroup G} {χ χ' : AddChar G ℂ} (h : χ ∈ charA M K)
    (h' : χ' ∈ charA M K) : χ * χ' ∈ charA M K := by
  rw [mem_charA_iff] at *
  intro x hx
  rw [AddChar.mul_apply, h x hx, h' x hx, one_mul]

lemma charA_inv {M : ℕ} {K : AddSubgroup G} {χ : AddChar G ℂ} (h : χ ∈ charA M K) :
    χ⁻¹ ∈ charA M K := by
  rw [mem_charA_iff] at *
  intro x hx
  rw [AddChar.inv_apply]
  exact h _ (by rw [smul_neg]; exact K.neg_mem hx)

lemma one_mem_charA (M : ℕ) (K : AddSubgroup G) : (1 : AddChar G ℂ) ∈ charA M K := by
  rw [mem_charA_iff]
  intro x _
  rfl

lemma exists_char_ne {M : ℕ} {K : AddSubgroup G} {x : G} (hx : ¬ M • x ∈ K) :
    ∃ χ₀ : AddChar G ℂ, χ₀ ∈ charA M K ∧ χ₀ x ≠ 1 := by
  have hne : (QuotientAddGroup.mk x : G ⧸ U M K) ≠ 0 := by
    rw [Ne, QuotientAddGroup.eq_zero_iff]; exact hx
  obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.2 hne
  refine ⟨ψ.compAddMonoidHom (QuotientAddGroup.mk' (U M K)), ?_, hψ⟩
  rw [mem_charA_iff]
  intro y hy
  show ψ (QuotientAddGroup.mk y) = 1
  rw [(QuotientAddGroup.eq_zero_iff y).2 hy, AddChar.map_zero_eq_one]

lemma mul_inv_apply (χ₀ a : AddChar G ℂ) (x : G) : χ₀ x * (χ₀⁻¹ * a) x = a x := by
  rw [AddChar.mul_apply, AddChar.inv_apply, ← mul_assoc, ← AddChar.map_add_eq_mul,
    add_neg_cancel, AddChar.map_zero_eq_one, one_mul]

/-- orthogonality for the characters in `𝒜` -/
lemma sum_charA (M : ℕ) (K : AddSubgroup G) (x : G) :
    ∑ χ ∈ Finset.univ.filter (· ∈ charA M K), χ x =
      if M • x ∈ K then ((Finset.univ.filter (· ∈ charA M K)).card : ℂ) else 0 := by
  split_ifs with hx
  · rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun χ hχ => ?_)
    rw [Finset.mem_filter, mem_charA_iff] at hχ
    rw [hχ.2 x hx, Nat.cast_one]
  · obtain ⟨χ₀, h₀, hne⟩ := exists_char_ne hx
    set S := ∑ χ ∈ Finset.univ.filter (· ∈ charA M K), χ x with hSdef
    have hS : S = χ₀ x * S := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun χ => χ₀⁻¹ * χ) (fun χ => χ₀ * χ) ?_ ?_ ?_ ?_ ?_
      · intro χ hχ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
        exact charA_mul (charA_inv h₀) hχ
      · intro χ hχ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
        exact charA_mul h₀ hχ
      · intro χ _
        simp only [← mul_assoc, mul_inv_cancel, one_mul]
      · intro χ _
        simp only [← mul_assoc, inv_mul_cancel, one_mul]
      · intro χ _
        exact (mul_inv_apply χ₀ χ x).symm
    have h2 : (1 - χ₀ x) * S = 0 := by rw [sub_mul, one_mul, ← hS, sub_self]
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd (sub_eq_zero.1 h).symm hne
    · exact h

lemma box_sum (χ : AddChar G ℂ) {d : ℕ} (h : ℕ) (g : Fin d → G) :
    Fchi χ h g (Fin.elim0 : Fin 0 → G) = ∑ z ∈ box (Fin d) h, χ (∑ i, z i • g i) := by
  unfold Fchi box
  rw [Fin.prod_univ_zero, mul_one, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [char_sum]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [AddChar.map_zsmul_eq_zpow]

lemma mem_LMd_iff {d : ℕ} (M : ℕ) (K : AddSubgroup G) (g : Fin d → G) (z : Fin d → ℤ) :
    z ∈ LMd M K g ↔ M • (∑ i, z i • g i) ∈ K := by
  unfold LMd preLattice
  rw [AddSubgroup.mem_comap]
  show (∑ i, z i • (M • g i)) ∈ K ↔ _
  rw [Finset.smul_sum]
  simp_rw [smul_comm (M : ℕ) (z _)]

lemma count_mul {d : ℕ} (M : ℕ) (K : AddSubgroup G) (h : ℕ) (g : Fin d → G) :
    ((((box (Fin d) h).filter fun z => z ∈ LMd M K g).card : ℕ) : ℂ) *
        ((Finset.univ.filter (· ∈ charA M K)).card : ℂ) =
      ∑ χ ∈ Finset.univ.filter (· ∈ charA M K), Fchi χ h g (Fin.elim0 : Fin 0 → G) := by
  have hf : ((box (Fin d) h).filter fun z => z ∈ LMd M K g) =
      (box (Fin d) h).filter fun z => M • (∑ i, z i • g i) ∈ K :=
    Finset.filter_congr (fun z _ => mem_LMd_iff M K g z)
  rw [hf]
  simp_rw [box_sum]
  rw [Finset.sum_comm]
  simp_rw [sum_charA]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

/-- kernel of a character as a subgroup -/
def charKer (χ : AddChar G ℂ) : AddSubgroup G where
  carrier := {t | χ t = 1}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [AddChar.map_add_eq_mul, ha, hb, one_mul]
  zero_mem' := AddChar.map_zero_eq_one χ
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    rw [AddChar.map_neg_eq_inv, ha, inv_one]

lemma mem_charKer {χ : AddChar G ℂ} {t : G} : t ∈ charKer χ ↔ χ t = 1 := Iff.rfl

lemma sum_subgroup_char (χ : AddChar G ℂ) (W : AddSubgroup G) :
    ∑ t ∈ Finset.univ.filter (· ∈ W), χ t =
      if W ≤ charKer χ then ((Finset.univ.filter (· ∈ W)).card : ℂ) else 0 := by
  split_ifs with hW
  · rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    rw [Finset.mem_filter] at ht
    rw [hW ht.2, Nat.cast_one]
  · obtain ⟨w₀, hw₀, hne⟩ := SetLike.not_le_iff_exists.1 hW
    rw [mem_charKer] at hne
    set S := ∑ t ∈ Finset.univ.filter (· ∈ W), χ t with hSdef
    have hS : S = χ w₀ * S := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun t => t - w₀) (fun t => t + w₀) ?_ ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact W.sub_mem ht hw₀
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact W.add_mem ht hw₀
      · intro t _
        simp
      · intro t _
        simp
      · intro t _
        rw [← AddChar.map_add_eq_mul]
        congr 1
        abel
    have h2 : (1 - χ w₀) * S = 0 := by rw [sub_mul, one_mul, ← hS, sub_self]
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd (sub_eq_zero.1 h).symm hne
    · exact h

lemma T_le_charKer {χ : AddChar G ℂ} {d : ℕ} {g : Fin d → G} (h : ∀ i, χ (g i) = 1) :
    AddSubgroup.closure (Set.range g) ≤ charKer χ := by
  rw [AddSubgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  exact h i

lemma U_le_charKer {M : ℕ} {K : AddSubgroup G} {χ : AddChar G ℂ} (h : χ ∈ charA M K) :
    U M K ≤ charKer χ := by
  intro x hx
  exact (mem_charA_iff χ).1 h x hx

lemma charA0_iff {d M : ℕ} {K : AddSubgroup G} {g : Fin d → G} (χ : AddChar G ℂ)
    (hχ : χ ∈ charA M K) :
    U M K ⊔ AddSubgroup.closure (Set.range g) ≤ charKer χ ↔ χ ∈ charA0 M K g := by
  constructor
  · intro hle
    refine ⟨hχ, fun i => ?_⟩
    exact hle (AddSubgroup.mem_sup_right (AddSubgroup.subset_closure ⟨i, rfl⟩))
  · rintro ⟨_, hi⟩
    exact sup_le (U_le_charKer hχ) (T_le_charKer hi)

lemma double_count {d : ℕ} (M : ℕ) (K : AddSubgroup G) (g : Fin d → G) :
    ((Finset.univ.filter (· ∈ charA0 M K g)).card : ℂ) *
        ((Finset.univ.filter (· ∈ U M K ⊔ AddSubgroup.closure (Set.range g))).card : ℂ) =
      ((Finset.univ.filter (· ∈ charA M K)).card : ℂ) *
        ((Finset.univ.filter (· ∈ U M K)).card : ℂ) := by
  set W := U M K ⊔ AddSubgroup.closure (Set.range g) with hW
  have key : ∑ χ ∈ Finset.univ.filter (· ∈ charA M K), ∑ t ∈ Finset.univ.filter (· ∈ W), χ t =
      ∑ t ∈ Finset.univ.filter (· ∈ W), ∑ χ ∈ Finset.univ.filter (· ∈ charA M K), χ t :=
    Finset.sum_comm
  simp_rw [sum_subgroup_char, sum_charA] at key
  rw [Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const_zero, add_zero,
    add_zero, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at key
  have e1 : (Finset.univ.filter (· ∈ charA M K)).filter (fun χ => W ≤ charKer χ) =
      Finset.univ.filter (· ∈ charA0 M K g) := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact (charA0_iff χ h1).1 h2
    · intro h; exact ⟨h.1, (charA0_iff χ h.1).2 h⟩
  have e2 : (Finset.univ.filter (· ∈ W)).filter (fun t => M • t ∈ K) =
      Finset.univ.filter (· ∈ U M K) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨AddSubgroup.mem_sup_left h, h⟩
  rw [e1, e2] at key
  rw [key, mul_comm]

lemma card_comap_nsmul (M : ℕ) (H : AddSubgroup G) (hH : H ≤ multSub G M) :
    Nat.card (H.comap (nsmulAddMonoidHom M)) = Nat.card H * (multSub G M).index := by
  have h1 := AddSubgroup.index_comap H (nsmulAddMonoidHom M : G →+ G)
  have h2 := AddSubgroup.relIndex_mul_index hH
  have h3 := AddSubgroup.card_mul_index (H.comap (nsmulAddMonoidHom M))
  have h4 := AddSubgroup.card_mul_index H
  have hr : (nsmulAddMonoidHom M : G →+ G).range = multSub G M := rfl
  rw [h1, hr] at h3
  rw [← h2] at h4
  have hG : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hne : H.relIndex (multSub G M) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h3; exact hG h3.symm
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hne)
  rw [h3, ← h4]
  ring

lemma U_eq_comap (M : ℕ) (K : AddSubgroup G) :
    U M K = (Kprime M K).comap (nsmulAddMonoidHom M) := by
  ext x
  simp only [U, Kprime, AddSubgroup.mem_comap, AddSubgroup.mem_inf]
  constructor
  · intro h; exact ⟨⟨x, rfl⟩, h⟩
  · intro h; exact h.2

lemma UT_eq_comap {d : ℕ} (M : ℕ) (K : AddSubgroup G) (g : Fin d → G) :
    U M K ⊔ AddSubgroup.closure (Set.range g) =
      (SM M g ⊔ Kprime M K).comap (nsmulAddMonoidHom M) := by
  set φ : G →+ G := nsmulAddMonoidHom M with hφ
  have hT : (AddSubgroup.closure (Set.range g)).map φ = SM M g := by
    rw [AddMonoidHom.map_closure]
    unfold SM
    congr 1
    rw [← Set.range_comp]
    rfl
  have hU : (U M K).map φ = Kprime M K := by
    unfold U Kprime
    rw [AddSubgroup.map_comap_eq]
    rfl
  have hker : φ.ker ≤ U M K := by
    intro x hx
    rw [AddMonoidHom.mem_ker] at hx
    show M • x ∈ K
    rw [show M • x = φ x from rfl, hx]
    exact K.zero_mem
  rw [← hT, ← hU, ← AddSubgroup.map_sup, AddSubgroup.comap_map_eq,
    sup_eq_left.2 (hker.trans le_sup_right), sup_comm]

lemma card_identity {d : ℕ} (M : ℕ) (K : AddSubgroup G) (g : Fin d → G) :
    Nat.card (U M K) * Nat.card (SM M g ⊔ Kprime M K : AddSubgroup G) =
      Nat.card (Kprime M K) *
        Nat.card (U M K ⊔ AddSubgroup.closure (Set.range g) : AddSubgroup G) := by
  have hK' : Kprime M K ≤ multSub G M := inf_le_left
  have hS : SM M g ⊔ Kprime M K ≤ multSub G M := by
    refine sup_le ?_ hK'
    unfold SM
    rw [AddSubgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨g i, rfl⟩
  rw [UT_eq_comap, U_eq_comap, card_comap_nsmul M _ hK', card_comap_nsmul M _ hS]
  ring

lemma card_filter_mem (W : AddSubgroup G) :
    (Finset.univ.filter (· ∈ W)).card = Nat.card W := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]

lemma V_mul_card {d : ℕ} (M : ℕ) (K : AddSubgroup G) (g : Fin d → G) (h : ℕ) :
    (Vh M K g h : ℂ) * ((Finset.univ.filter (· ∈ charA M K)).card : ℂ) =
      ((Finset.univ.filter (· ∈ charA0 M K g)).card : ℂ) * (2 * h + 1 : ℂ) ^ d := by
  have hdc := double_count M K g
  have hci := card_identity M K g
  rw [card_filter_mem, card_filter_mem] at hdc
  set a0 := ((Finset.univ.filter (· ∈ charA0 M K g)).card : ℂ)
  set a := ((Finset.univ.filter (· ∈ charA M K)).card : ℂ)
  have hw : (Nat.card (U M K ⊔ AddSubgroup.closure (Set.range g) : AddSubgroup G) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.card_pos.ne'
  have hs : (Nat.card (SM M g ⊔ Kprime M K : AddSubgroup G) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.card_pos.ne'
  have hci' : (Nat.card (U M K) : ℂ) * (Nat.card (SM M g ⊔ Kprime M K : AddSubgroup G) : ℂ) =
      (Nat.card (Kprime M K) : ℂ) *
        (Nat.card (U M K ⊔ AddSubgroup.closure (Set.range g) : AddSubgroup G) : ℂ) := by
    exact_mod_cast hci
  have key : a0 * (Nat.card (SM M g ⊔ Kprime M K : AddSubgroup G) : ℂ) =
      a * (Nat.card (Kprime M K) : ℂ) := by
    apply mul_right_cancel₀ hw
    calc a0 * (Nat.card (SM M g ⊔ Kprime M K : AddSubgroup G) : ℂ) *
          (Nat.card (U M K ⊔ AddSubgroup.closure (Set.range g) : AddSubgroup G) : ℂ)
        = (a0 * (Nat.card (U M K ⊔ AddSubgroup.closure (Set.range g) : AddSubgroup G) : ℂ)) *
          (Nat.card (SM M g ⊔ Kprime M K : AddSubgroup G) : ℂ) := by ring
      _ = a * ((Nat.card (U M K) : ℂ) * (Nat.card (SM M g ⊔ Kprime M K : AddSubgroup G) : ℂ)) := by
          rw [hdc]; ring
      _ = a * (Nat.card (Kprime M K) : ℂ) *
          (Nat.card (U M K ⊔ AddSubgroup.closure (Set.range g) : AddSubgroup G) : ℂ) := by
          rw [hci']; ring
  unfold Vh
  push_cast
  rw [div_mul_eq_mul_div, div_eq_iff hs]
  linear_combination (-(2 * (h : ℂ) + 1) ^ d) * key

lemma char_ne_zero (χ : AddChar G ℂ) (x : G) : χ x ≠ 0 := by
  intro h0
  have := AddChar.map_add_eq_mul χ x (-x)
  rw [add_neg_cancel, AddChar.map_zero_eq_one, h0, zero_mul] at this
  exact one_ne_zero this

/-- the Dirichlet kernel -/
noncomputable def Dk (h : ℕ) (ω : ℂ) : ℂ := ∑ v ∈ Finset.Icc (-(h : ℤ)) h, ω ^ v

lemma Dk_one (h : ℕ) : Dk h 1 = 2 * h + 1 := by
  unfold Dk
  simp only [one_zpow, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
  have : ((h : ℤ) + 1 - -(h : ℤ)).toNat = 2 * h + 1 := by omega
  rw [this]
  push_cast
  ring

lemma Dk_eq_geom (h : ℕ) {ω : ℂ} (hω : ω ≠ 0) :
    Dk h ω = ω ^ (-(h : ℤ)) * ∑ u ∈ Finset.range (2 * h + 1), ω ^ u := by
  unfold Dk
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun v => (v + h).toNat) (fun u => (u : ℤ) - h) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_Icc] at hv
    simp only [Finset.mem_range]
    omega
  · intro u hu
    simp only [Finset.mem_range] at hu
    simp only [Finset.mem_Icc]
    omega
  · intro v hv
    simp only [Finset.mem_Icc] at hv
    show (((v + h).toNat : ℕ) : ℤ) - h = v
    omega
  · intro u _
    show (((u : ℤ) - h + h).toNat) = u
    omega
  · intro v hv
    simp only [Finset.mem_Icc] at hv
    rw [← zpow_natCast, ← zpow_add₀ hω]
    congr 1
    omega

lemma norm_geom_le {ω : ℂ} {q : ℕ} (hq : 0 < q) (hωq : ω ^ q = 1) (hω1 : ω ≠ 1) (N : ℕ) :
    ‖∑ u ∈ Finset.range N, ω ^ u‖ ≤ (q : ℝ) - 1 := by
  have hnorm : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hωq hq.ne'
  have hN : ω ^ N = ω ^ (N % q) := by
    conv_lhs => rw [← Nat.mod_add_div N q, pow_add, pow_mul, hωq, one_pow, mul_one]
  have e : ∑ u ∈ Finset.range N, ω ^ u = ∑ u ∈ Finset.range (N % q), ω ^ u := by
    rw [geom_sum_eq hω1, geom_sum_eq hω1, hN]
  rw [e]
  have hlt : ((N % q : ℕ) : ℝ) + 1 ≤ q := by exact_mod_cast Nat.mod_lt N hq
  calc ‖∑ u ∈ Finset.range (N % q), ω ^ u‖ ≤ ∑ u ∈ Finset.range (N % q), ‖ω ^ u‖ :=
        norm_sum_le _ _
    _ = ((N % q : ℕ) : ℝ) := by simp [norm_pow, hnorm]
    _ ≤ (q : ℝ) - 1 := by linarith

lemma norm_Dk_le {ω : ℂ} {q : ℕ} (hq : 0 < q) (hωq : ω ^ q = 1) (hω1 : ω ≠ 1) (h : ℕ) :
    ‖Dk h ω‖ ≤ (q : ℝ) - 1 := by
  have hω0 : ω ≠ 0 := by
    rintro rfl
    rw [zero_pow hq.ne'] at hωq
    exact zero_ne_one hωq
  have hnorm : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hωq hq.ne'
  rw [Dk_eq_geom h hω0, norm_mul, norm_zpow, hnorm, one_zpow, one_mul]
  exact norm_geom_le hq hωq hω1 _

/-- the roots of unity of order at most `Qn` -/
noncomputable def Rset (Qn : ℕ) : Finset ℂ :=
  (Finset.Icc 1 Qn).biUnion (fun q => Polynomial.nthRootsFinset q (1 : ℂ))

lemma mem_Rset {Qn : ℕ} {ω : ℂ} : ω ∈ Rset Qn ↔ ∃ q, 1 ≤ q ∧ q ≤ Qn ∧ ω ^ q = 1 := by
  unfold Rset
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨q, hq, hω⟩
    rw [Finset.mem_Icc] at hq
    exact ⟨q, hq.1, hq.2, (Polynomial.mem_nthRootsFinset (by omega) _).1 hω⟩
  · rintro ⟨q, h1, h2, hω⟩
    exact ⟨q, Finset.mem_Icc.2 ⟨h1, h2⟩, (Polynomial.mem_nthRootsFinset (by omega) _).2 hω⟩

lemma one_mem_Rset {Qn : ℕ} (hQ : 1 ≤ Qn) : (1 : ℂ) ∈ Rset Qn :=
  mem_Rset.2 ⟨1, le_rfl, hQ, one_pow 1⟩

lemma card_Rset_le (Qn : ℕ) : (Rset Qn).card ≤ Qn * Qn := by
  unfold Rset
  calc ((Finset.Icc 1 Qn).biUnion (fun q => Polynomial.nthRootsFinset q (1 : ℂ))).card
      ≤ ∑ q ∈ Finset.Icc 1 Qn, (Polynomial.nthRootsFinset q (1 : ℂ)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ q ∈ Finset.Icc 1 Qn, Qn := by
        apply Finset.sum_le_sum
        intro q hq
        rw [Finset.mem_Icc] at hq
        calc (Polynomial.nthRootsFinset q (1 : ℂ)).card
            ≤ Multiset.card (Polynomial.nthRoots q (1 : ℂ)) := by
              rw [Polynomial.nthRootsFinset_def]; exact Multiset.toFinset_card_le _
          _ ≤ q := Polynomial.card_nthRoots q 1
          _ ≤ Qn := hq.2
    _ = Qn * Qn := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; simp

/-- the weight bounding the Dirichlet kernel on `Rset` -/
noncomputable def wt (h : ℕ) (Q : ℝ) (ω : ℂ) : ℝ := if ω = 1 then 2 * h + 1 else Q

lemma wt_nonneg (h : ℕ) {Q : ℝ} (hQ : 0 ≤ Q) (ω : ℂ) : 0 ≤ wt h Q ω := by
  unfold wt; split_ifs <;> positivity

lemma norm_Dk_le_wt (h : ℕ) {Qn : ℕ} {Q : ℝ} (hQn : (Qn : ℝ) ≤ Q) {ω : ℂ} (hω : ω ∈ Rset Qn) :
    ‖Dk h ω‖ ≤ wt h Q ω := by
  unfold wt
  split_ifs with h1
  · rw [h1, Dk_one]
    have : ((2 * (h : ℂ) + 1) : ℂ) = (((2 * h + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    push_cast; ring_nf; exact le_refl _
  · obtain ⟨q, hq1, hqQ, hωq⟩ := mem_Rset.1 hω
    have := norm_Dk_le (by omega : 0 < q) hωq h1 h
    have hq' : (q : ℝ) ≤ Qn := by exact_mod_cast hqQ
    linarith

lemma Fchi_eq_prod {d : ℕ} (χ : AddChar G ℂ) (h : ℕ) (g : Fin d → G) :
    Fchi χ h g (Fin.elim0 : Fin 0 → G) = ∏ i, Dk h (χ (g i)) := by
  unfold Fchi Dk
  rw [Fin.prod_univ_zero, mul_one]

lemma fiber_card_le {d : ℕ} (M : ℕ) (K : AddSubgroup G) (g : Fin d → G) (u : Fin d → ℂ) :
    ((Finset.univ.filter (· ∈ charAminus M K g)).filter (fun χ => (fun i => χ (g i)) = u)).card ≤
      (Finset.univ.filter (· ∈ charA0 M K g)).card := by
  set S := (Finset.univ.filter (· ∈ charAminus M K g)).filter (fun χ => (fun i => χ (g i)) = u)
    with hSdef
  rcases S.eq_empty_or_nonempty with hS | ⟨χ₁, hχ₁⟩
  · rw [hS, Finset.card_empty]; exact Nat.zero_le _
  · have h₁ := Finset.mem_filter.1 hχ₁
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁
    apply Finset.card_le_card_of_injOn (fun χ => χ * χ₁⁻¹)
    · intro χ hχ
      rw [Finset.mem_coe] at hχ ⊢
      have hχ' := Finset.mem_filter.1 hχ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ' ⊢
      refine ⟨charA_mul hχ'.1.1 (charA_inv h₁.1.1), fun i => ?_⟩
      have e1 := congrFun hχ'.2 i
      have e2 := congrFun h₁.2 i
      rw [AddChar.mul_apply, AddChar.inv_apply', e1, ← e2, mul_inv_cancel₀ (char_ne_zero _ _)]
    · intro χ _ χ' _ hEq
      simpa using hEq

lemma sum_norm_Fchi_le {d : ℕ} (M : ℕ) (K : AddSubgroup G) (g : Fin d → G) (h : ℕ) :
    ∑ χ ∈ Finset.univ.filter (· ∈ charAminus M K g), ‖Fchi χ h g (Fin.elim0 : Fin 0 → G)‖ ≤
      ((Finset.univ.filter (· ∈ charA0 M K g)).card : ℝ) *
        ((2 * h + 1 + Real.exp (30 * d)) ^ d - (2 * h + 1) ^ d) := by
  set Q := Real.exp (10 * d) with hQdef
  set Qn := ⌊Q⌋₊ with hQndef
  have hQ0 : 0 ≤ Q := (Real.exp_pos _).le
  have hQ1 : (1 : ℝ) ≤ Q := Real.one_le_exp (by positivity)
  have hQn1 : 1 ≤ Qn := Nat.le_floor (by exact_mod_cast hQ1)
  have hQnQ : (Qn : ℝ) ≤ Q := Nat.floor_le hQ0
  set R := Rset Qn with hRdef
  set Am := Finset.univ.filter (· ∈ charAminus M K g) with hAm
  set A0 := Finset.univ.filter (· ∈ charA0 M K g) with hA0
  set P' := (Fintype.piFinset fun _ : Fin d => R).erase (fun _ => 1) with hP'
  set W : (Fin d → ℂ) → ℝ := fun u => ∏ i, wt h Q (u i) with hW
  have hWnn : ∀ u, 0 ≤ W u := fun u => Finset.prod_nonneg (fun i _ => wt_nonneg h hQ0 _)
  -- values of characters of small order lie in `R`
  have hval : ∀ χ ∈ Am, ∀ i, χ (g i) ∈ R := by
    intro χ hχ i
    simp only [hAm, Finset.mem_filter, Finset.mem_univ, true_and] at hχ
    obtain ⟨_, _, hord⟩ := hχ
    have hpos : 0 < orderOf χ := orderOf_pos χ
    refine mem_Rset.2 ⟨orderOf χ, hpos, Nat.le_floor hord, ?_⟩
    rw [← AddChar.pow_apply, pow_orderOf_eq_one, AddChar.one_apply]
  have hmaps : ∀ χ ∈ Am, (fun i => χ (g i)) ∈ P' := by
    intro χ hχ
    rw [hP', Finset.mem_erase]
    refine ⟨?_, Fintype.mem_piFinset.2 (fun i => hval χ hχ i)⟩
    intro hEq
    simp only [hAm, Finset.mem_filter, Finset.mem_univ, true_and] at hχ
    exact hχ.2.1 ⟨hχ.1, fun i => congrFun hEq i⟩
  -- step 1: bound each term
  have step1 : ∑ χ ∈ Am, ‖Fchi χ h g (Fin.elim0 : Fin 0 → G)‖ ≤
      ∑ χ ∈ Am, W (fun i => χ (g i)) := by
    apply Finset.sum_le_sum
    intro χ hχ
    rw [Fchi_eq_prod, norm_prod]
    apply Finset.prod_le_prod (fun i _ => norm_nonneg _)
    intro i _
    exact norm_Dk_le_wt h hQnQ (hval χ hχ i)
  -- step 2: fiberwise
  have step2 : ∑ χ ∈ Am, W (fun i => χ (g i)) ≤ (A0.card : ℝ) * ∑ u ∈ P', W u := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u _
    rw [Finset.sum_congr rfl (fun χ hχ => by rw [(Finset.mem_filter.1 hχ).2]),
      Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (hWnn u)
    exact_mod_cast fiber_card_le M K g u
  -- step 3: evaluate the sum over `P'`
  have h1R : (1 : ℂ) ∈ R := one_mem_Rset hQn1
  have hsumW : ∑ u ∈ P', W u = (∑ ω ∈ R, wt h Q ω) ^ d - (2 * h + 1) ^ d := by
    rw [hP', Finset.sum_erase_eq_sub (Fintype.mem_piFinset.2 (fun _ => h1R)), hW,
      Finset.sum_prod_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp [wt]
  have hsumR : ∑ ω ∈ R, wt h Q ω ≤ 2 * h + 1 + Real.exp (30 * d) := by
    rw [← Finset.add_sum_erase R _ h1R]
    have e1 : wt h Q 1 = 2 * h + 1 := by simp [wt]
    have e2 : ∑ ω ∈ R.erase 1, wt h Q ω = ((R.erase 1).card : ℝ) * Q := by
      rw [Finset.sum_congr rfl (fun ω hω => by
        rw [wt, if_neg (Finset.ne_of_mem_erase hω)]), Finset.sum_const, nsmul_eq_mul]
    rw [e1, e2]
    have hcard : ((R.erase 1).card : ℝ) ≤ Q * Q := by
      have h1 : (R.erase 1).card ≤ R.card := Finset.card_erase_le
      have h2 := card_Rset_le Qn
      have h3 : ((R.erase 1).card : ℝ) ≤ (Qn : ℝ) * Qn := by exact_mod_cast h1.trans h2
      nlinarith
    have hE : Real.exp (30 * d) = Q * Q * Q := by
      rw [hQdef, ← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [hE]
    nlinarith
  have hsumR0 : 0 ≤ ∑ ω ∈ R, wt h Q ω := Finset.sum_nonneg (fun ω _ => wt_nonneg h hQ0 ω)
  calc ∑ χ ∈ Am, ‖Fchi χ h g (Fin.elim0 : Fin 0 → G)‖
      ≤ (A0.card : ℝ) * ∑ u ∈ P', W u := step1.trans step2
    _ = (A0.card : ℝ) * ((∑ ω ∈ R, wt h Q ω) ^ d - (2 * h + 1) ^ d) := by rw [hsumW]
    _ ≤ (A0.card : ℝ) * ((2 * h + 1 + Real.exp (30 * d)) ^ d - (2 * h + 1) ^ d) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have := pow_le_pow_left₀ hsumR0 hsumR d
        linarith


lemma exp_two_ge : (7.38 : ℝ) ≤ Real.exp 2 := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  have := pow_le_pow_left₀ (by norm_num) he.le 2
  have h' : (7.38 : ℝ) ≤ (2.7182818283 : ℝ) ^ 2 := by norm_num
  linarith

lemma exp_three_ge : (20 : ℝ) ≤ Real.exp 3 := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h3]
  have := pow_le_pow_left₀ (by norm_num) he.le 3
  have h' : (20 : ℝ) ≤ (2.7182818283 : ℝ) ^ 3 := by norm_num
  linarith

lemma exp_ge_five_mul (d : ℕ) (hd : 3 ≤ d) : 5 * (d : ℝ) ≤ Real.exp d := by
  have h3 := exp_three_ge
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have e : Real.exp d = Real.exp 3 * Real.exp (d - 3) := by rw [← Real.exp_add]; ring_nf
  rw [e]
  have h4 := Real.add_one_le_exp ((d : ℝ) - 3)
  have := mul_le_mul h3 h4 (by linarith) (by positivity)
  linarith

lemma real_bound (d h : ℕ) (hd : 2 ≤ d) (hh : Real.exp (31 * d) ≤ h) :
    (1 + Real.exp (30 * d) / (2 * h + 1)) ^ d - 1 ≤ 0.145 * Real.exp (31 * d) / h := by
  set E := Real.exp (30 * d) with hE
  set ed := Real.exp d with hed
  have hE0 : 0 < E := Real.exp_pos _
  have hed0 : 0 < ed := Real.exp_pos _
  have h31 : Real.exp (31 * d) = E * ed := by rw [hE, hed, ← Real.exp_add]; ring_nf
  have hh0 : (0 : ℝ) < h := lt_of_lt_of_le (Real.exp_pos _) hh
  set y := E / h with hy
  have hy0 : 0 ≤ y := by positivity
  have hyle : y * ed ≤ 1 := by
    rw [hy, div_mul_eq_mul_div, div_le_one hh0, ← h31]; exact hh
  set x := E / (2 * h + 1) with hx
  have hx0 : 0 ≤ x := by positivity
  have hxle : x ≤ y / 2 := by
    rw [hx, hy, div_div, div_le_div_iff_of_pos_left hE0 (by positivity) (by positivity)]
    linarith
  have goal_rhs : 0.145 * Real.exp (31 * d) / h = 0.145 * ed * y := by
    rw [h31, hy]; ring
  rw [goal_rhs]
  rcases Nat.lt_or_ge d 3 with hd3 | hd3
  · have hd2 : d = 2 := by omega
    have he2 : (7.38 : ℝ) ≤ ed := by rw [hed, hd2]; push_cast; exact exp_two_ge
    rw [hd2]
    have k1 : x * x ≤ (y / 2) * (y / 2) := mul_le_mul hxle hxle hx0 (by positivity)
    have k2 : y * (y * ed) ≤ y * 1 := mul_le_mul_of_nonneg_left hyle hy0
    have k3 : 0 ≤ (ed - 7.38) * (y * y) := mul_nonneg (by linarith) (by positivity)
    have k4 : 0 ≤ (ed - 7.38) * y := mul_nonneg (by linarith) hy0
    nlinarith
  · have h5 := exp_ge_five_mul d hd3
    have hd0 : (0 : ℝ) < d := by have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
                                 linarith
    set t := (d : ℝ) * x with ht
    have ht0 : 0 ≤ t := by positivity
    have hdy : (d : ℝ) * y ≤ 1 / 5 := by
      have : (d : ℝ) * y * ed ≤ d := by nlinarith
      have h6 : (d : ℝ) * y * (5 * d) ≤ (d : ℝ) * y * ed :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
      nlinarith
    have ht1 : t ≤ 1 / 10 := by
      have : t ≤ (d : ℝ) * (y / 2) := mul_le_mul_of_nonneg_left hxle hd0.le
      linarith
    -- (1+x)^d ≤ exp t
    have hpow : (1 + x) ^ d ≤ Real.exp t := by
      have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      calc (1 + x) ^ d ≤ Real.exp x ^ d := pow_le_pow_left₀ (by linarith) h1 d
        _ = Real.exp t := by rw [ht, Real.exp_nat_mul]
    -- exp t * (1 - t) ≤ 1
    have hexp : Real.exp t * (1 - t) ≤ 1 := by
      have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
      have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      calc Real.exp t * (1 - t) ≤ Real.exp t * Real.exp (-t) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = 1 := h2
    have hu1 : 1 ≤ Real.exp t := Real.one_le_exp ht0
    have hu : Real.exp t ≤ 10 / 9 := by nlinarith
    have k1 : Real.exp t - 1 ≤ 10 / 9 * t := by nlinarith
    have k2 : t ≤ (d : ℝ) * (y / 2) := mul_le_mul_of_nonneg_left hxle hd0.le
    have k3 : 0.725 * (d : ℝ) * y ≤ 0.145 * ed * y := by
      have := mul_le_mul_of_nonneg_right h5 hy0
      nlinarith
    have k4 : 0 ≤ (d : ℝ) * y := by positivity
    nlinarith


lemma finsum_eq_sum_filter (s : Set (AddChar G ℂ)) (f : AddChar G ℂ → ℂ) :
    ∑ᶠ χ ∈ s, f χ = ∑ χ ∈ Finset.univ.filter (· ∈ s), f χ := by
  rw [finsum_mem_eq_toFinset_sum]
  congr 1
  ext χ
  simp

lemma ncard_eq_card_filter (s : Set (AddChar G ℂ)) :
    s.ncard = (Finset.univ.filter (· ∈ s)).card := by
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext χ
  simp

lemma split_sum {d : ℕ} (M : ℕ) (K : AddSubgroup G) (g : Fin d → G) (f : AddChar G ℂ → ℂ) :
    ∑ χ ∈ Finset.univ.filter (· ∈ charA M K), f χ =
      ∑ χ ∈ Finset.univ.filter (· ∈ charA0 M K g), f χ +
      ∑ χ ∈ Finset.univ.filter (· ∈ charAminus M K g), f χ +
      ∑ χ ∈ Finset.univ.filter (· ∈ charAplus M K g), f χ := by
  have e1 : (Finset.univ.filter (· ∈ charA M K)).filter (· ∈ charA0 M K g) =
      Finset.univ.filter (· ∈ charA0 M K g) := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, h2⟩; exact h2
    · intro h2; exact ⟨h2.1, h2⟩
  have e2 : ((Finset.univ.filter (· ∈ charA M K)).filter (fun χ => χ ∉ charA0 M K g)).filter
      (fun χ => (orderOf χ : ℝ) ≤ Real.exp (10 * d)) =
      Finset.univ.filter (· ∈ charAminus M K g) := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, charAminus, Set.mem_setOf_eq]
    tauto
  have e3 : ((Finset.univ.filter (· ∈ charA M K)).filter (fun χ => χ ∉ charA0 M K g)).filter
      (fun χ => ¬ (orderOf χ : ℝ) ≤ Real.exp (10 * d)) =
      Finset.univ.filter (· ∈ charAplus M K g) := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, charAplus, Set.mem_setOf_eq,
      not_le]
    tauto
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (· ∈ charA M K))
      (· ∈ charA0 M K g),
    ← Finset.sum_filter_add_sum_filter_not
      ((Finset.univ.filter (· ∈ charA M K)).filter (fun χ => χ ∉ charA0 M K g))
      (fun χ => (orderOf χ : ℝ) ≤ Real.exp (10 * d)), e1, e2, e3, add_assoc]

lemma Vh_pos {d : ℕ} (M : ℕ) (K : AddSubgroup G) (g : Fin d → G) (h : ℕ) : 0 < Vh M K g h := by
  unfold Vh
  have h1 : (0 : ℝ) < Nat.card (Kprime M K) := by exact_mod_cast Nat.card_pos
  have h2 : (0 : ℝ) < Nat.card (SM M g ⊔ Kprime M K : AddSubgroup G) := by
    exact_mod_cast Nat.card_pos
  exact div_pos (mul_pos h1 (by positivity)) h2

lemma conj1 {d : ℕ} (M : ℕ) (K : AddSubgroup G) (g : Fin d → G) (h : ℕ) :
    ((((box (Fin d) h).filter fun z => z ∈ LMd M K g).card : ℕ) : ℂ) =
        (Vh M K g h : ℂ) * (1 + epsh M K g h) + Eh M K g h := by
  set A := Finset.univ.filter (· ∈ charA M K) with hA
  set A0 := Finset.univ.filter (· ∈ charA0 M K g) with hA0
  set Am := Finset.univ.filter (· ∈ charAminus M K g) with hAm
  set Ap := Finset.univ.filter (· ∈ charAplus M K g) with hAp
  have hcount := count_mul M K h g
  have hsplit := split_sum M K g (fun χ => Fchi χ h g (Fin.elim0 : Fin 0 → G))
  have hA0sum : ∑ χ ∈ A0, Fchi χ h g (Fin.elim0 : Fin 0 → G) = (A0.card : ℂ) * (2 * h + 1) ^ d := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun χ hχ => ?_)
    simp only [hA0, Finset.mem_filter, Finset.mem_univ, true_and] at hχ
    rw [Fchi_eq_prod]
    simp_rw [hχ.2, Dk_one]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_one, one_mul]
  have hV := V_mul_card M K g h
  have hAne : (A.card : ℂ) ≠ 0 := by
    have : (1 : AddChar G ℂ) ∈ A := by
      simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]; exact one_mem_charA M K
    exact_mod_cast (Finset.card_pos.2 ⟨1, this⟩).ne'
  have hV0 : (Vh M K g h : ℂ) ≠ 0 := by exact_mod_cast (Vh_pos M K g h).ne'
  have heps : epsh M K g h = 1 / ((Vh M K g h : ℂ) * (A.card : ℂ)) *
      ∑ χ ∈ Am, Fchi χ h g (Fin.elim0 : Fin 0 → G) := by
    unfold epsh; rw [finsum_eq_sum_filter, ncard_eq_card_filter]
  have hEh : Eh M K g h = 1 / (A.card : ℂ) * ∑ χ ∈ Ap, Fchi χ h g (Fin.elim0 : Fin 0 → G) := by
    unfold Eh; rw [finsum_eq_sum_filter, ncard_eq_card_filter]
  rw [heps, hEh]
  have e : ((((box (Fin d) h).filter fun z => z ∈ LMd M K g).card : ℕ) : ℂ) =
      ((Vh M K g h : ℂ) * A.card + ∑ χ ∈ Am, Fchi χ h g (Fin.elim0 : Fin 0 → G) +
        ∑ χ ∈ Ap, Fchi χ h g (Fin.elim0 : Fin 0 → G)) / A.card := by
    rw [eq_div_iff hAne, hcount, hsplit, hA0sum, hV]
  rw [e]
  field_simp
  try ring

lemma conj2 {d : ℕ} (M : ℕ) (K : AddSubgroup G) (g : Fin d → G) (h : ℕ) :
    ‖epsh M K g h‖ ≤ (1 + Real.exp (30 * d) / (2 * h + 1)) ^ d - 1 := by
  set A := Finset.univ.filter (· ∈ charA M K) with hA
  set A0 := Finset.univ.filter (· ∈ charA0 M K g) with hA0
  set Am := Finset.univ.filter (· ∈ charAminus M K g) with hAm
  have hV := V_mul_card M K g h
  have hVr : Vh M K g h * (A.card : ℝ) = (A0.card : ℝ) * (2 * h + 1) ^ d := by
    exact_mod_cast hV
  have hA0pos : (0 : ℝ) < A0.card := by
    have : (1 : AddChar G ℂ) ∈ A0 := by
      simp only [hA0, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨one_mem_charA M K, fun i => AddChar.one_apply _⟩
    exact_mod_cast Finset.card_pos.2 ⟨1, this⟩
  have hb := sum_norm_Fchi_le M K g h
  have heps : epsh M K g h = 1 / ((Vh M K g h : ℂ) * (A.card : ℂ)) *
      ∑ χ ∈ Am, Fchi χ h g (Fin.elim0 : Fin 0 → G) := by
    unfold epsh; rw [finsum_eq_sum_filter, ncard_eq_card_filter]
  rw [heps, norm_mul]
  have hnorm1 : ‖1 / ((Vh M K g h : ℂ) * (A.card : ℂ))‖ =
      1 / ((A0.card : ℝ) * (2 * h + 1) ^ d) := by
    rw [← hVr, norm_div, norm_one, norm_mul, Complex.norm_real, Complex.norm_natCast,
      Real.norm_of_nonneg (Vh_pos M K g h).le]
  rw [hnorm1]
  have hpos : (0 : ℝ) < 2 * h + 1 := by positivity
  have hpd : (0 : ℝ) < (2 * h + 1) ^ d := by positivity
  calc 1 / ((A0.card : ℝ) * (2 * h + 1) ^ d) * ‖∑ χ ∈ Am, Fchi χ h g (Fin.elim0 : Fin 0 → G)‖
      ≤ 1 / ((A0.card : ℝ) * (2 * h + 1) ^ d) *
          ∑ χ ∈ Am, ‖Fchi χ h g (Fin.elim0 : Fin 0 → G)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ 1 / ((A0.card : ℝ) * (2 * h + 1) ^ d) *
          ((A0.card : ℝ) * ((2 * h + 1 + Real.exp (30 * d)) ^ d - (2 * h + 1) ^ d)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (1 + Real.exp (30 * d) / (2 * h + 1)) ^ d - 1 := by
        rw [show (1 : ℝ) + Real.exp (30 * d) / (2 * h + 1) =
          (2 * h + 1 + Real.exp (30 * d)) / (2 * h + 1) by field_simp; try ring, div_pow]
        field_simp

end P2M_b9e708d9

open P2M_b9e708d9 in
open Classical in
theorem solution (G : Type*) [AddCommGroup G] [Fintype G] (K : AddSubgroup G) (d M h : ℕ)
    (hd : 1 ≤ d) (hM : 1 ≤ M) (hh : 1 ≤ h) (g : Fin d → G) :
    ((((box (Fin d) h).filter fun z => z ∈ LMd M K g).card : ℕ) : ℂ) =
        (Vh M K g h : ℂ) * (1 + epsh M K g h) + Eh M K g h ∧
      ‖epsh M K g h‖ ≤ (1 + Real.exp (30 * d) / (2 * h + 1)) ^ d - 1 ∧
      (2 ≤ d → Real.exp (31 * d) ≤ h → ‖epsh M K g h‖ ≤ 0.145 * Real.exp (31 * d) / h) := by
  refine ⟨conj1 M K g h, conj2 M K g h, fun hd2 hh2 => ?_⟩
  exact (conj2 M K g h).trans (real_bound d h hd2 hh2)
