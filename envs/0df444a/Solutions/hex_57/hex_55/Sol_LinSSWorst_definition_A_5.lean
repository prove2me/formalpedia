-- Prove2me | solution 1 for LinSSWorst.definition_A_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T16:37:35.831712+00:00
-- url     : https://prove2.me/submissions/face5a06-c2ad-4b76-9577-6f20f7ac3f9b

import Mathlib
import Definitions.hex_7e.hex_58.Def_LinSSWorst_Realizes
import Definitions.hex_af.hex_05.Def_LinSSWorst_additiveMap

open LinSSWorst

theorem additiveShares_sum {F : Type*} [Field F] (m : ℕ) (a : F) (r : Fin m → F) :
    ∑ j, additiveShares m a r j = a := by
  rw [Fin.sum_univ_castSucc]
  simp [additiveShares]

theorem additiveShares_add {F : Type*} [Field F] (m : ℕ) (a : F) (r : Fin m → F)
    (v : Fin (m + 1) → F) (hv : ∑ j, v j = 0) :
    additiveShares m a (r + fun k => v k.castSucc) = additiveShares m a r + v := by
  rw [Fin.sum_univ_castSucc] at hv
  funext j
  simp only [additiveShares, Pi.add_apply]
  split_ifs with h
  · rfl
  · have hj : j = Fin.last m := Fin.ext (by have := j.isLt; simp; omega)
    subst hj
    rw [Finset.sum_add_distrib]
    linear_combination -hv

theorem extend_sum_zero {F : Type*} [Field F] {m : ℕ} (P : Fin (m + 1) → Prop)
    [DecidablePred P] (j₀ : Fin (m + 1)) (hj₀ : ¬ P j₀) (z : {j // P j} → F) :
    ∃ v : Fin (m + 1) → F, ∑ j, v j = 0 ∧ ∀ j : {j // P j}, v j = z j := by
  let z₀ : Fin (m + 1) → F := fun j => if h : P j then z ⟨j, h⟩ else 0
  refine ⟨z₀ - Pi.single j₀ (∑ j, z₀ j), ?_, ?_⟩
  · simp [Finset.sum_sub_distrib]
  · intro j
    have hne : (j : Fin (m + 1)) ≠ j₀ := fun h => hj₀ (h ▸ j.2)
    simp [z₀, j.2, hne]

theorem uniform_of_shift {α β : Type*} [Fintype α] [Nonempty α] [AddGroup α]
    [Fintype β] [Nonempty β] [AddGroup β] (g : α → β)
    (hg : ∀ z : β, ∃ w : α, ∀ r, g (r + w) = g r + z) :
    (PMF.uniformOfFintype α).map g = PMF.uniformOfFintype β := by
  classical
  set μ := (PMF.uniformOfFintype α).map g
  have hinv : ∀ y z, μ (y + z) = μ y := by
    intro y z
    obtain ⟨w, hw⟩ := hg z
    simp only [μ, PMF.map_apply]
    rw [← (Equiv.addRight w).tsum_eq]
    congr 1
    funext r
    simp only [Equiv.coe_addRight, PMF.uniformOfFintype_apply]
    exact if_congr (by rw [hw r]; exact add_left_inj z) rfl rfl
  have hc : ∀ y, μ y = μ 0 := fun y => by simpa using hinv 0 y
  have hsum : (Fintype.card β : ENNReal) * μ 0 = 1 := by
    rw [← μ.tsum_coe, tsum_fintype]
    simp [hc, Finset.card_univ]
  ext y
  rw [hc, PMF.uniformOfFintype_apply]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hsum)

theorem solution {F : Type*} [Field F] [Fintype F] (m : ℕ) :
    (∀ (a : F) (r : Fin m → F), ∑ j, LinSSWorst.additiveShares m a r j = a) ∧
    (∀ (a : F) (S : Finset (Fin (m + 1))), S ≠ Finset.univ →
      (PMF.uniformOfFintype (Fin m → F)).map (fun r (j : S) => LinSSWorst.additiveShares m a r j) =
        PMF.uniformOfFintype (S → F)) ∧
    LinSSWorst.IsAccessStructure (fun x : Fin (m + 1) → Bool => decide (∀ j, x j = true)) ∧
    LinSSWorst.Realizes (fun x : Fin (m + 1) → Bool => decide (∀ j, x j = true))
      (LinSSWorst.additiveMap F m) := by
  classical
  refine ⟨additiveShares_sum m, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a S hS
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_of_ssubset (Finset.ssubset_univ_iff.mpr hS)
    apply uniform_of_shift
    intro z
    obtain ⟨v, hv0, hvz⟩ := extend_sum_zero (· ∈ S) j₀ hj₀ z
    refine ⟨fun k => v k.castSucc, fun r => ?_⟩
    funext j
    rw [additiveShares_add m a r v hv0, Pi.add_apply, hvz]
    rfl
  · intro x y hxy
    by_cases h : ∀ j, x j = true
    · have : ∀ j, y j = true := fun j => by
        have := hxy j; rw [h j] at this; exact top_le_iff.mp this
      simp [h, this]
    · simp [h]
  · simp only [decide_eq_false_iff_not, not_forall]
    exact ⟨0, by simp⟩
  · intro x hx
    simp only [decide_eq_true_eq] at hx
    refine ⟨fun v => ∑ j, v ⟨j, hx j⟩ 0, fun s r => ?_⟩
    exact additiveShares_sum m s r
  · intro x hx s s'
    simp only [decide_eq_false_iff_not, not_forall, Bool.not_eq_true] at hx
    obtain ⟨j₀, hj₀⟩ := hx
    have key : ∀ a : F, (PMF.uniformOfFintype (Fin m → F)).map
        (fun r => view x (additiveMap F m (a, r))) =
        PMF.uniformOfFintype ((j : {j : Fin (m + 1) // x j = true}) → Fin 1 → F) := by
      intro a
      apply uniform_of_shift
      intro z
      obtain ⟨v, hv0, hvz⟩ := extend_sum_zero (fun j => x j = true) j₀
        (by simp [hj₀]) (fun j => z j 0)
      refine ⟨fun k => v k.castSucc, fun r => ?_⟩
      funext j t
      have ht : t = 0 := Subsingleton.elim _ _
      subst ht
      show additiveShares m a (r + fun k => v k.castSucc) j = additiveShares m a r j + z j 0
      rw [additiveShares_add m a r v hv0, Pi.add_apply, hvz]
    rw [key s, key s']
