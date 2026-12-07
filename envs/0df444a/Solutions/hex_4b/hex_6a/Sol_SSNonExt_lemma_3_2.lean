-- Prove2me | solution 1 for SSNonExt.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T16:59:45.889184+00:00
-- url     : https://prove2.me/submissions/c055ccbc-9830-4b0d-a308-83f16467f314

import Mathlib
import Definitions.hex_fa.hex_a5.Def_SSNonExt_IsPrivate
import Definitions.hex_bd.hex_70.Def_SSNonExt_sourceClass

open SSNonExt

theorem ssnonext_map_uniform {X Y : Type*} [Fintype X] [DecidableEq Y] (s : Finset X)
    (hs : s.Nonempty) (f : X → Y) (hinj : Set.InjOn f s) (t : Finset Y) (ht : t.Nonempty)
    (himg : s.image f = t) : (PMF.uniformOfFinset s hs).map f = PMF.uniformOfFinset t ht := by
  subst himg
  ext y
  rw [PMF.map_apply, tsum_fintype, PMF.uniformOfFinset_apply, Finset.card_image_of_injOn hinj]
  by_cases hy : y ∈ s.image f
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [if_pos hy, Finset.sum_eq_single x]
    · simp [PMF.uniformOfFinset_apply, hx]
    · intro x' _ hne
      by_cases hx' : x' ∈ s
      · rw [if_neg]; intro h; exact hne (hinj hx' hx h.symm)
      · simp [PMF.uniformOfFinset_apply, hx']
    · simp
  · rw [if_neg hy]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ s
    · rw [if_neg]; rintro rfl; exact hy (Finset.mem_image_of_mem f hx)
    · simp [PMF.uniformOfFinset_apply, hx]

theorem ssnonext_F_image {b : ℕ} (T : Finset (V b)) (m : V b) :
    (Omega T).image (F m) = shareSupport T := by
  ext ⟨t, x⟩
  simp only [Omega, shareSupport, Finset.mem_image, Finset.mem_union, Finset.mem_univ, true_and,
    Finset.mem_compl]
  constructor
  · rintro ⟨⟨br, i⟩, hk, he⟩
    rcases hk with (⟨j, hj, hji⟩ | ⟨j, hj, hji⟩) | ⟨j, hj, hji⟩ <;> cases hji <;>
      simp [F] at he <;> obtain ⟨rfl, rfl⟩ := he <;> simp_all
  · rintro (⟨y, hy⟩ | ⟨i, hi, hie⟩)
    · cases hy
      by_cases hT : x - m ∈ T
      · exact ⟨(Branch.C, x - m), Or.inl (Or.inl ⟨_, hT, rfl⟩), by simp [F]⟩
      · exact ⟨(Branch.L, x - m), Or.inl (Or.inr ⟨_, hT, rfl⟩), by simp [F]⟩
    · cases hie
      exact ⟨(Branch.R, x), Or.inr ⟨_, hi, rfl⟩, by simp [F]⟩

theorem ssnonext_F_inj {b : ℕ} (T : Finset (V b)) (m : V b) : Set.InjOn (F m) (Omega T) := by
  rintro ⟨br, i⟩ hk ⟨br', i'⟩ hk' he
  simp only [Omega, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
    Finset.mem_coe, Finset.mem_compl] at hk hk'
  rcases hk with (⟨j, hj, hji⟩ | ⟨j, hj, hji⟩) | ⟨j, hj, hji⟩ <;> cases hji <;>
  rcases hk' with (⟨j', hj', hji'⟩ | ⟨j', hj', hji'⟩) | ⟨j', hj', hji'⟩ <;> cases hji' <;>
    simp [F] at he <;> subst he <;> simp_all

theorem ssnonext_G_image {b : ℕ} (α : V b) (hα0 : α ≠ 0) (T : Finset (V b)) (m : V b) :
    (Omega T).image (G α m) = shareSupport T := by
  ext ⟨t, x⟩
  simp only [Omega, shareSupport, Finset.mem_image, Finset.mem_union, Finset.mem_univ, true_and,
    Finset.mem_compl]
  constructor
  · rintro ⟨⟨br, i⟩, hk, he⟩
    rcases hk with (⟨j, hj, hji⟩ | ⟨j, hj, hji⟩) | ⟨j, hj, hji⟩ <;> cases hji <;>
      simp [G] at he <;> obtain ⟨rfl, rfl⟩ := he <;> simp_all
  · rintro (⟨y, hy⟩ | ⟨i, hi, hie⟩)
    · cases hy
      have hx : α * ((x - m) / α) + m = x := by rw [mul_div_cancel₀ _ hα0]; ring
      by_cases hT : (x - m) / α ∈ T
      · exact ⟨(Branch.C, (x - m) / α), Or.inl (Or.inl ⟨_, hT, rfl⟩), by simp [G, hx]⟩
      · exact ⟨(Branch.R, (x - m) / α), Or.inr ⟨_, hT, rfl⟩, by simp [G, hx]⟩
    · cases hie
      exact ⟨(Branch.L, x), Or.inl (Or.inr ⟨_, hi, rfl⟩), by simp [G]⟩

theorem ssnonext_G_inj {b : ℕ} (α : V b) (hα0 : α ≠ 0) (T : Finset (V b)) (m : V b) :
    Set.InjOn (G α m) (Omega T) := by
  rintro ⟨br, i⟩ hk ⟨br', i'⟩ hk' he
  simp only [Omega, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
    Finset.mem_coe, Finset.mem_compl] at hk hk'
  rcases hk with (⟨j, hj, hji⟩ | ⟨j, hj, hji⟩) | ⟨j, hj, hji⟩ <;> cases hji <;>
  rcases hk' with (⟨j', hj', hji'⟩ | ⟨j', hj', hji'⟩) | ⟨j', hj', hji'⟩ <;> cases hji' <;>
    simp [G, hα0] at he <;> subst he <;> simp_all

theorem solution (b : ℕ) (hb : 2 ≤ b) (α : V b) (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    (∀ (T : Finset (V b)) (m : V b),
        (srcP T).map (F m) = PMF.uniformOfFinset (shareSupport T) (shareSupport_nonempty T) ∧
        (srcP T).map (G α m) = PMF.uniformOfFinset (shareSupport T) (shareSupport_nonempty T)) ∧
      IsPrivate 2 0 (srcClass b) (scheme α) := by
  have unif : ∀ (T : Finset (V b)) (m : V b),
      (srcP T).map (F m) = PMF.uniformOfFinset (shareSupport T) (shareSupport_nonempty T) ∧
      (srcP T).map (G α m) = PMF.uniformOfFinset (shareSupport T) (shareSupport_nonempty T) :=
    fun T m => ⟨ssnonext_map_uniform _ _ _ (ssnonext_F_inj T m) _ _ (ssnonext_F_image T m),
      ssnonext_map_uniform _ _ _ (ssnonext_G_inj α hα0 T m) _ _ (ssnonext_G_image α hα0 T m)⟩
  refine ⟨unif, ?_⟩
  rintro P ⟨T, rfl⟩ J hJ m m'
  suffices h : (srcP T).map (shrJ (scheme α) J m) = (srcP T).map (shrJ (scheme α) J m') by
    rw [h]; simp [TV, IsingLTL.BeliefProp.tvDist]
  rcases Finset.card_le_one.mp (by omega : J.card ≤ 1) with hJ1
  by_cases hne : J.Nonempty
  · obtain ⟨j, hj⟩ := hne
    have key : ∀ m₀ : V b, shrJ (scheme α) J m₀ =
        (fun (c : Share b) (_ : J) => c) ∘ (fun k => scheme α m₀ k j) := by
      intro m₀; funext k j'
      simp only [shrJ, Function.comp]
      rw [hJ1 _ j'.2 _ hj]
    have hj2 : (srcP T).map (fun k => scheme α m k j) = (srcP T).map (fun k => scheme α m' k j) := by
      fin_cases j
      · show (srcP T).map (F m) = (srcP T).map (F m')
        rw [(unif T m).1, (unif T m').1]
      · show (srcP T).map (G α m) = (srcP T).map (G α m')
        rw [(unif T m).2, (unif T m').2]
    rw [key m, key m', ← PMF.map_comp, ← PMF.map_comp, hj2]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    congr 1
    funext k j
    exact absurd j.2 (Finset.notMem_empty _)
