-- Prove2me | solution 1 for CSPIdealMem.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:14:32.673208+00:00
-- url     : https://prove2.me/submissions/1890d3af-d3da-41dd-a1d9-0f3682d520f5

import Mathlib
import Definitions.hex_1e.hex_1e.Def_CSPIdealMem_Indicator

open CSPIdealMem

namespace P2M_b6560761

open Finset

lemma card_level_dvd {γ : Type*} [Fintype γ] [DecidableEq γ] {p : ℕ} [hp : Fact p.Prime]
    (σ : Equiv.Perm γ) (hσ : σ ^ p = 1) (hfix : ∀ x, σ x ≠ x) (P : γ → Prop) [DecidablePred P]
    (hP : ∀ x, P (σ x) ↔ P x) : p ∣ Fintype.card {x // P x} := by
  have h1 : (σ.subtypePerm hP) ^ (p ^ 1) = 1 := by
    rw [pow_one, Equiv.Perm.subtypePerm_pow]; ext x; simp [hσ]
  have h2 := Equiv.Perm.card_compl_support_modEq (p := p) (n := 1) h1
  have h3 : (σ.subtypePerm hP).supportᶜ = ∅ := by
    ext x
    simp only [Finset.mem_compl, Equiv.Perm.mem_support, ne_eq, not_not, Finset.notMem_empty,
      iff_false]
    intro hx
    exact hfix x.1 (congrArg Subtype.val hx)
  rw [h3] at h2
  simp at h2
  exact (Nat.modEq_zero_iff_dvd.mp h2.symm)

lemma orbit_sum_dvd {γ : Type*} [Fintype γ] [DecidableEq γ] {p : ℕ} [hp : Fact p.Prime]
    (σ : Equiv.Perm γ) (hσ : σ ^ p = 1) (hfix : ∀ x, σ x ≠ x) (F : γ → ℤ)
    (hF : ∀ x, F (σ x) = F x) : (p : ℤ) ∣ ∑ x, F x := by
  rw [Finset.sum_comp (fun b => b) F]
  apply Finset.dvd_sum
  intro b _
  have hc : p ∣ #{a ∈ univ | F a = b} := by
    have := card_level_dvd σ hσ hfix (fun x => F x = b) (fun x => by simp [hF])
    rwa [Fintype.card_subtype] at this
  obtain ⟨k, hk⟩ := hc
  rw [hk, nsmul_eq_mul]; push_cast; exact ⟨k * b, by ring⟩

def rot (p : ℕ) (β : Type*) : Equiv.Perm (Fin p → β) where
  toFun a := a ∘ finRotate p
  invFun a := a ∘ (finRotate p).symm
  left_inv a := by funext i; simp only [Function.comp_apply, Equiv.apply_symm_apply]
  right_inv a := by funext i; simp only [Function.comp_apply, Equiv.symm_apply_apply]

lemma rot_apply (p : ℕ) (β : Type*) (a : Fin p → β) : rot p β a = a ∘ finRotate p := rfl

lemma rot_pow_apply (p : ℕ) (β : Type*) (k : ℕ) (a : Fin p → β) :
    ((rot p β) ^ k) a = a ∘ ⇑((finRotate p) ^ k) := by
  induction k generalizing a with
  | zero => ext; simp
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih]
    ext i
    simp [rot_apply, pow_succ']

lemma finRotate_pow_self (p : ℕ) (hp : 2 ≤ p) : (finRotate p) ^ p = 1 := by
  have h : orderOf (finRotate p) = p := by
    rw [← Equiv.Perm.lcm_cycleType, cycleType_finRotate_of_le hp]
    simp
  have := pow_orderOf_eq_one (finRotate p)
  rwa [h] at this

lemma rot_pow_self (p : ℕ) (hp : 2 ≤ p) (β : Type*) : (rot p β) ^ p = 1 := by
  ext a i
  rw [rot_pow_apply, finRotate_pow_self p hp]
  simp

lemma const_of_rot_fixed {p : ℕ} {β : Type*} (a : Fin p → β) (h : a ∘ finRotate p = a)
    (i j : Fin p) : a i = a j := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := i.pos; omega⟩
  have hstep : ∀ x : Fin (m + 1), a (x + 1) = a x := by
    intro x
    have := congrFun h x
    simpa [finRotate_apply] using this
  have hk : ∀ x : Fin (m+1), a x = a 0 := by
    intro x
    induction x using Fin.induction with
    | zero => rfl
    | succ x ih => rw [← Fin.coeSucc_eq_succ, hstep, ih]
  rw [hk i, hk j]


lemma frob {β : Type*} [Fintype β] [DecidableEq β] {p : ℕ} [hp : Fact p.Prime]
    (τ : (Fin p → β) → β) (hid : ∀ c, τ (fun _ => c) = c)
    (hcyc : ∀ a, τ (a ∘ finRotate p) = τ a) (w : β → ℤ) (b : β) :
    (p : ℤ) ∣ (∑ a : Fin p → β, if τ a = b then ∏ j, w (a j) else 0) - w b := by
  classical
  set F : (Fin p → β) → ℤ := fun a => if τ a = b then ∏ j, w (a j) else 0 with hFdef
  let C : (Fin p → β) → Prop := fun a => ∃ c, a = fun _ => c
  rw [← Finset.sum_filter_add_sum_filter_not univ C]
  have hconst : ∑ a ∈ univ.filter C, F a = w b ^ p := by
    have : univ.filter C = univ.image (fun c : β => (fun _ : Fin p => c)) := by
      ext a; simp [C, eq_comm]
    rw [this, Finset.sum_image (by intro x _ y _ hxy; exact congrFun hxy ⟨0, hp.out.pos⟩)]
    simp [F, hid]
  have hnc : (p : ℤ) ∣ ∑ a ∈ univ.filter (fun a => ¬ C a), F a := by
    rw [Finset.sum_subtype (univ.filter (fun a => ¬ C a)) (p := fun a => ¬ C a) (by simp)]
    have hrotC : ∀ a, C (rot p β a) ↔ C a := by
      intro a
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨c, ?_⟩
        funext i
        have := congrFun hc ((finRotate p).symm i)
        simpa [rot_apply] using this
      · rintro ⟨c, rfl⟩
        exact ⟨c, rfl⟩
    have hinv : ∀ a, ¬ C (rot p β a) ↔ ¬ C a := fun a => not_congr (hrotC a)
    apply orbit_sum_dvd ((rot p β).subtypePerm hinv)
    · rw [Equiv.Perm.subtypePerm_pow]; ext x; simp [rot_pow_self p hp.out.two_le β]
    · intro x hx
      apply x.2
      have h1 : rot p β x.1 = x.1 := congrArg Subtype.val hx
      refine ⟨x.1 ⟨0, hp.out.pos⟩, ?_⟩
      funext i
      exact const_of_rot_fixed x.1 h1 i ⟨0, hp.out.pos⟩
    · intro x
      simp only [Equiv.Perm.subtypePerm_apply, F, rot_apply, hcyc]
      congr 1
      exact Equiv.prod_comp (finRotate p) (fun j => w (x.1 j))
  have hferm : (p : ℤ) ∣ w b ^ p - w b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.pow_card, sub_self]
  rw [hconst]
  have : (w b ^ p + ∑ a ∈ univ.filter (fun a => ¬ C a), F a) - w b
      = (w b ^ p - w b) + ∑ a ∈ univ.filter (fun a => ¬ C a), F a := by ring
  rw [this]; exact dvd_add hferm hnc


lemma int_of_dvd_all {p : ℕ} (hp : 2 ≤ p) (M : ℤ) (h : ∀ k : ℕ, (p : ℤ) ^ k ∣ M) : M = 0 := by
  by_contra hM
  have h1 := h M.natAbs
  have h2 : p ^ M.natAbs ∣ M.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr h1
    simpa [Int.natAbs_pow] using this
  have h3 := Nat.le_of_dvd (Int.natAbs_pos.mpr hM) h2
  have h4 : M.natAbs < p ^ M.natAbs := Nat.lt_pow_self (by omega)
  omega

lemma den_clear2 {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (q : ∀ i, κ i → ℚ) (i : ι) (a : κ i) :
    ∃ m : ℤ, ((∏ i', ∏ a', (q i' a').den : ℕ) : ℚ) * q i a = m := by
  have hd : (q i a).den ∣ ∏ i', ∏ a', (q i' a').den :=
    dvd_trans (Finset.dvd_prod_of_mem (fun a' => (q i a').den) (Finset.mem_univ a))
      (Finset.dvd_prod_of_mem (fun i' => ∏ a', (q i' a').den) (Finset.mem_univ i))
  obtain ⟨k, hk⟩ := hd
  refine ⟨k * (q i a).num, ?_⟩
  rw [hk]; push_cast
  rw [mul_comm ((q i a).den : ℚ) (k : ℚ), mul_assoc, Rat.den_mul_eq_num]

lemma den_prod_ne_zero {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (q : ∀ i, κ i → ℚ) : ((∏ i', ∏ a', (q i' a').den : ℕ) : ℚ) ≠ 0 := by
  have : (∏ i', ∏ a', (q i' a').den : ℕ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr (fun a _ => (q i a).den_ne_zero))
  exact_mod_cast this

lemma key {α : Type} [Fintype α] [DecidableEq α] {n d p : ℕ} [hp : Fact p.Prime]
    (t : (Fin p → α) → α) (hti : IsIdempotent t) (htc : IsCyclic t) (z : Bd α n d)
    (hz : IsIntegral z) :
    ∃ r : Bd α n d, IsIntegral r ∧ Tt t (fun _ => z) = z + (p : ℚ) • r := by
  classical
  choose w hw using hz
  have hdiv : ∀ (S : Sd n d) (b : ↥S.1 → α), ∃ m : ℤ, Tt t (fun _ => z) S b = z S b + p * m := by
    intro S b
    obtain ⟨m, hm⟩ := frob (β := ↥S.1 → α) (fun a x => t (fun j => a j x))
      (by intro c; funext x; exact hti (c x))
      (by intro a; funext x; exact (htc.2 (fun j => a j x)).symm) (w S) b
    refine ⟨m, ?_⟩
    have hT : Tt t (fun _ => z) S b = ((∑ a : Fin p → (↥S.1 → α),
        if (fun x => t (fun j => a j x)) = b then ∏ j, w S (a j) else 0 : ℤ) : ℚ) := by
      unfold Tt
      push_cast
      refine Finset.sum_congr rfl (fun a _ => ?_)
      split_ifs <;> simp [hw]
    rw [hT, hw]
    have h2 : (∑ a : Fin p → (↥S.1 → α),
        if (fun x => t (fun j => a j x)) = b then ∏ j, w S (a j) else 0 : ℤ) = w S b + p * m := by
      linarith [hm]
    rw [h2]; push_cast; ring
  choose m hm using hdiv
  refine ⟨fun S b => (m S b : ℚ), fun S b => ⟨m S b, rfl⟩, ?_⟩
  funext S b
  simp [hm]

end P2M_b6560761

open P2M_b6560761 in
theorem solution {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {n d p : ℕ} (hp : p.Prime) (t : (Fin p → α) → α)
    (hti : IsIdempotent t) (htc : IsCyclic t) (H : Submodule ℚ (Bd α n d))
    (hH : ClosedUnder t H) :
    H = Submodule.span ℚ {w | ∃ h : Fin p → Bd α n d, (∀ j, h j ∈ H) ∧ w = Tt t h} ∧
    H = Submodule.span ℚ {w | ∃ v ∈ H, IsIntegral v ∧ w = Tt t (fun _ => v)} := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set W := Submodule.span ℚ {w | ∃ v ∈ H, IsIntegral v ∧ w = Tt t (fun _ => v)} with hW
  have hWH : W ≤ H := Submodule.span_le.mpr (by rintro w ⟨v, hv, -, rfl⟩; exact hH _ (fun _ => hv))
  have hΛ : ∀ z ∈ H, IsIntegral z → z ∈ W := by
    intro z hzH hz
    by_contra hzW
    obtain ⟨f, hfz, hfW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hzW inferInstance
    have hfW' : ∀ w ∈ W, f w = 0 := by
      intro w hw
      have h1 : f w ∈ W.map f := Submodule.mem_map_of_mem hw
      have h2 : f w ∈ (⊥ : Submodule ℚ ℚ) := hfW ▸ h1
      exact (Submodule.mem_bot ℚ).mp h2
    set c : ∀ S : Sd n d, (↥S.1 → α) → ℚ := fun S a => f (Pi.single S (Pi.single a 1)) with hc
    set Dn : ℕ := ∏ S, ∏ a, (c S a).den with hDn
    have hfdecomp : ∀ y : Bd α n d, f y = ∑ S, ∑ a, y S a * c S a := by
      intro y
      conv_lhs => rw [← Finset.univ_sum_single y]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      have hyS : Pi.single (M := fun S : Sd n d => (↥S.1 → α) → ℚ) S (y S)
          = ∑ a, y S a • Pi.single (M := fun S : Sd n d => (↥S.1 → α) → ℚ) S (Pi.single a 1) := by
        conv_lhs => rw [pi_eq_sum_univ' (y S)]
        rw [← AddMonoidHom.single_apply, map_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [AddMonoidHom.single_apply, Pi.single_smul]
      rw [hyS, map_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [map_smul, smul_eq_mul]
    have hDnint : ∀ y : Bd α n d, IsIntegral y → ∃ M : ℤ, (Dn : ℚ) * f y = M := by
      intro y hy
      choose wy hwy using hy
      have hcl : ∀ S a, ∃ m : ℤ, (Dn : ℚ) * c S a = m := fun S a => den_clear2 c S a
      choose mc hmc using hcl
      refine ⟨∑ S, ∑ a, wy S a * mc S a, ?_⟩
      rw [hfdecomp, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl (fun S _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [hwy, ← hmc]; ring
    have hdesc : ∀ k : ℕ, ∀ y ∈ H, IsIntegral y → ∃ m : ℤ, (Dn : ℚ) * f y = (p : ℚ) ^ k * m := by
      intro k
      induction k with
      | zero =>
        intro y _ hy
        obtain ⟨M, hM⟩ := hDnint y hy
        exact ⟨M, by simp [hM]⟩
      | succ k ih =>
        intro y hyH hy
        obtain ⟨r, hr, hTr⟩ := key t hti htc y hy
        have hrH : r ∈ H := by
          have h1 : (p : ℚ) • r ∈ H := by
            have : (p : ℚ) • r = Tt t (fun _ => y) - y := by rw [hTr]; abel
            rw [this]; exact H.sub_mem (hH _ (fun _ => hyH)) hyH
          have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
          have := H.smul_mem (p : ℚ)⁻¹ h1
          rwa [smul_smul, inv_mul_cancel₀ hp0, one_smul] at this
        have hTW : Tt t (fun _ => y) ∈ W := Submodule.subset_span ⟨y, hyH, hy, rfl⟩
        have hfy : f y = -(p : ℚ) * f r := by
          have := hfW' _ hTW
          rw [hTr, map_add, map_smul, smul_eq_mul] at this
          linarith
        obtain ⟨m, hm⟩ := ih r hrH hr
        refine ⟨-m, ?_⟩
        rw [hfy]
        calc (Dn : ℚ) * (-(p:ℚ) * f r) = -(p : ℚ) * ((Dn : ℚ) * f r) := by ring
          _ = _ := by rw [hm]; push_cast; ring
    obtain ⟨M, hM⟩ := hDnint z hz
    have hM0 : M = 0 := by
      apply int_of_dvd_all hp.two_le M
      intro k
      obtain ⟨m, hm⟩ := hdesc k z hzH hz
      refine ⟨m, ?_⟩
      have : ((M : ℤ) : ℚ) = (((p : ℤ) ^ k * m : ℤ) : ℚ) := by rw [← hM, hm]; push_cast; ring
      exact_mod_cast this
    have hDn0 : (Dn : ℚ) ≠ 0 := den_prod_ne_zero c
    apply hfz
    rw [hM0] at hM
    simpa [hDn0] using hM
  have hHW : H ≤ W := by
    intro h hh
    have hDh0 := den_prod_ne_zero h
    set Dh : ℕ := ∏ S, ∏ a, (h S a).den with hDh
    have hint : IsIntegral ((Dh : ℚ) • h) := by
      intro S a
      obtain ⟨m, hm⟩ := den_clear2 h S a
      exact ⟨m, by simp only [Pi.smul_apply, smul_eq_mul]; exact hm⟩
    have h1 : (Dh : ℚ) • h ∈ W := hΛ _ (H.smul_mem _ hh) hint
    have := W.smul_mem (Dh : ℚ)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hDh0, one_smul] at this
  refine ⟨le_antisymm ?_ ?_, le_antisymm hHW hWH⟩
  · calc H ≤ W := hHW
      _ ≤ _ := Submodule.span_mono (by rintro w ⟨v, hv, -, rfl⟩; exact ⟨fun _ => v, fun _ => hv, rfl⟩)
  · exact Submodule.span_le.mpr (by rintro w ⟨h, hh, rfl⟩; exact hH h hh)
