-- Prove2me | solution 1 for FoundationsML.MultiClass.multiclass_margin_event_trace_count_vc
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:33:58.554237+00:00
-- url     : https://prove2.me/submissions/85cc95a2-0943-47fd-a670-3a6952218853

import Mathlib
import Definitions.hex_a8.hex_bb.Def_FoundationsML_RademacherVC_HasVCDim
import Theorems.hex_5a.hex_74.Thm_FoundationsML_RademacherVC_sauer_lemma
import Theorems.hex_d9.hex_c3.Thm_FoundationsML_MultiClass_haussler_long_cover_size_bound
import Theorems.hex_c5.hex_1c.Thm_FoundationsML_MultiClass_multiclass_vote_margin_set_count

open FoundationsML.RademacherVC FoundationsML.MultiClass

open Finset in
theorem solution {X Y : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y]
    (H : Set (X × Y → Bool)) (d m N : ℕ)
    (hH : HasVCDim H d) (hd : 1 ≤ d) (hdm : d ≤ m * Fintype.card Y) (hN : 0 < N)
    (x : Fin m → X) (y : Fin m → Y) :
    (Nat.card {t : Fin m → Y → Bool // ∃ h ∈ H, t = fun i l => h (x i, l)} : ℝ) ≤
      (Real.exp 1 * m * Fintype.card Y / d) ^ d ∧
    ((Set.range (fun v : Fin N → H => fun i l =>
        (1 / (N : ℝ)) * ∑ k, (if (v k : X × Y → Bool) (x i, l) then 1 else 0))).ncard : ℝ) ≤
      (Real.exp 1 * m * Fintype.card Y / d) ^ (d * N) ∧
    ((Set.range (fun v : Fin N → H => fun i =>
        (1 / (N : ℝ)) * ∑ k, (if (v k : X × Y → Bool) (x i, y i) then 1 else 0) -
          (univ.erase (y i)).sup' univ_nontrivial.erase_nonempty
            (fun l => (1 / (N : ℝ)) * ∑ k, (if (v k : X × Y → Bool) (x i, l) then 1 else 0)))).ncard
        : ℝ) ≤ (Real.exp 1 * m * Fintype.card Y / d) ^ (d * N) ∧
    ∃ 𝒜 : Finset (Finset (Fin m)),
      (𝒜.card : ℝ) ≤ (N + 1) * (Real.exp 1 * m * Fintype.card Y / d) ^ (d * N) ∧
      ∀ (v : Fin N → H) (θ : ℝ), 0 < θ →
        univ.filter (fun i => θ / 2 <
          (1 / (N : ℝ)) * ∑ k, (if (v k : X × Y → Bool) (x i, y i) then 1 else 0) -
          (univ.erase (y i)).sup' univ_nontrivial.erase_nonempty
            (fun l => (1 / (N : ℝ)) * ∑ k, (if (v k : X × Y → Bool) (x i, l) then 1 else 0))) ∈ 𝒜 := by
  classical
  set k := Fintype.card Y with hk
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set B : ℝ := Real.exp 1 * m * k / d with hB
  have hB0 : 0 ≤ B := by positivity
  set T0 : Finset (Fin m → Y → Bool) :=
    univ.filter (fun t => ∃ h ∈ H, t = fun i l => h (x i, l)) with hT0
  -- Sauer on the km points (x_i, l)
  have hT0card : (T0.card : ℝ) ≤ B ^ d := by
    let e : Fin m × Y ≃ Fin (m * k) :=
      (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin Y)).trans finProdFinEquiv
    let z : Fin (m * k) → X × Y := fun j => (x (e.symm j).1, (e.symm j).2)
    let Φ : (Fin m → Y → Bool) → (Fin (m * k) → Bool) := fun t j => t (e.symm j).1 (e.symm j).2
    have hinj : ∀ t t', Φ t = Φ t' → t = t' := by
      intro t t' h
      funext i l
      have := congrFun h (e (i, l))
      simpa [Φ] using this
    have h1 : T0.card ≤ (univ.filter (fun s : Fin (m * k) → Bool => ∃ h ∈ H, s = h ∘ z)).card := by
      refine card_le_card_of_injOn Φ ?_ (fun t _ t' _ h => hinj t t' h)
      intro t ht
      obtain ⟨h, hh, rfl⟩ := (mem_filter.1 ht).2
      refine mem_filter.2 ⟨mem_univ _, h, hh, ?_⟩
      funext j
      rfl
    have h2 : (univ.filter (fun s : Fin (m * k) → Bool => ∃ h ∈ H, s = h ∘ z)).card ≤
        GrowthFunction H (m * k) := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      unfold GrowthFunction
      refine le_ciSup (f := fun x : Fin (m * k) → X × Y =>
        Nat.card {t : Fin (m * k) → Bool // ∃ h ∈ H, t = h ∘ x}) ⟨2 ^ (m * k), ?_⟩ z
      rintro _ ⟨w, rfl⟩
      calc Nat.card {t : Fin (m * k) → Bool // ∃ h ∈ H, t = h ∘ w}
          ≤ Nat.card (Fin (m * k) → Bool) := by
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
            exact Fintype.card_subtype_le _
        _ = 2 ^ (m * k) := by simp
    have h3 := sauer_lemma H d hH (m * k)
    have h4 := haussler_long_cover_size_bound (m * k) d hd hdm 1 one_pos le_rfl
    simp only [div_one, one_pow, mul_one, one_mul] at h4
    calc (T0.card : ℝ) ≤ ((∑ i ∈ range (d + 1), (m * k).choose i : ℕ) : ℝ) := by
          exact_mod_cast (h1.trans h2).trans h3
      _ = ∑ i ∈ range (d + 1), ((m * k).choose i : ℝ) := by push_cast; rfl
      _ ≤ (Real.exp 1 * ((m * k : ℕ) : ℝ) / d) ^ d := h4
      _ = B ^ d := by rw [hB]; push_cast; ring_nf
  have hT0N : ((T0.card ^ N : ℕ) : ℝ) ≤ B ^ (d * N) := by
    push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hT0card N
  have hcardpi : (Fintype.piFinset fun _ : Fin N => T0).card = T0.card ^ N := by
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  have hmemT : ∀ v : Fin N → H,
      (fun k i l => (v k : X × Y → Bool) (x i, l)) ∈ Fintype.piFinset fun _ => T0 := by
    intro v
    exact Fintype.mem_piFinset.2 fun k => mem_filter.2 ⟨mem_univ _, (v k : X × Y → Bool), (v k).2, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact hT0card
  ·
    have hS : Set.range (fun v : Fin N → H => (fun τ i l => (1 / (N : ℝ)) * ∑ k, (if τ k i l then 1 else 0)) (fun k i l => (v k : X × Y → Bool) (x i, l))) ⊆ (((Fintype.piFinset fun _ : Fin N => T0).image
        (fun τ i l => (1 / (N : ℝ)) * ∑ k, (if τ k i l then 1 else 0))) : Set (Fin m → Y → ℝ)) := by
      rintro _ ⟨v, rfl⟩
      exact mem_coe.2 (mem_image.2 ⟨_, hmemT v, rfl⟩)
    have := Set.ncard_le_ncard hS (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at this
    calc _ ≤ (((Fintype.piFinset fun _ : Fin N => T0).image (fun τ i l => (1 / (N : ℝ)) * ∑ k, (if τ k i l then 1 else 0))).card : ℝ) := by
          exact_mod_cast this
      _ ≤ ((T0.card ^ N : ℕ) : ℝ) := by exact_mod_cast hcardpi ▸ card_image_le
      _ ≤ _ := hT0N
  ·
    have hS : Set.range (fun v : Fin N → H => (fun τ i => (1 / (N : ℝ)) * ∑ k, (if τ k i (y i) then 1 else 0) -
        (univ.erase (y i)).sup' univ_nontrivial.erase_nonempty
          (fun l => (1 / (N : ℝ)) * ∑ k, (if τ k i l then 1 else 0))) (fun k i l => (v k : X × Y → Bool) (x i, l))) ⊆ (((Fintype.piFinset fun _ : Fin N => T0).image
        (fun τ i => (1 / (N : ℝ)) * ∑ k, (if τ k i (y i) then 1 else 0) -
        (univ.erase (y i)).sup' univ_nontrivial.erase_nonempty
          (fun l => (1 / (N : ℝ)) * ∑ k, (if τ k i l then 1 else 0)))) : Set (Fin m → ℝ)) := by
      rintro _ ⟨v, rfl⟩
      exact mem_coe.2 (mem_image.2 ⟨_, hmemT v, rfl⟩)
    have := Set.ncard_le_ncard hS (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at this
    calc _ ≤ (((Fintype.piFinset fun _ : Fin N => T0).image (fun τ i => (1 / (N : ℝ)) * ∑ k, (if τ k i (y i) then 1 else 0) -
        (univ.erase (y i)).sup' univ_nontrivial.erase_nonempty
          (fun l => (1 / (N : ℝ)) * ∑ k, (if τ k i l then 1 else 0)))).card : ℝ) := by
          exact_mod_cast this
      _ ≤ ((T0.card ^ N : ℕ) : ℝ) := by exact_mod_cast hcardpi ▸ card_image_le
      _ ≤ _ := hT0N
  · set T : Finset (Fin m → Y → ℝ) := T0.image (fun t i l => if t i l then (1 : ℝ) else 0) with hT
    obtain ⟨𝒜, h𝒜, h𝒜mem⟩ := multiclass_vote_margin_set_count (H := H) m N hN x y
      (fun η z l => if (η : X × Y → Bool) (z, l) then (1 : ℝ) else 0)
      (fun η z l => by by_cases hb : (η : X × Y → Bool) (z, l) <;> simp [hb]) T
      (fun η => mem_image.2 ⟨fun i l => (η : X × Y → Bool) (x i, l),
        mem_filter.2 ⟨mem_univ _, (η : X × Y → Bool), η.2, rfl⟩, rfl⟩)
    refine ⟨𝒜, ?_, fun v θ hθ => h𝒜mem v θ hθ⟩
    have hTc : T.card ≤ T0.card := card_image_le
    calc (𝒜.card : ℝ) ≤ ((N + 1) * T.card ^ N : ℕ) := by exact_mod_cast h𝒜
      _ ≤ ((N + 1) * T0.card ^ N : ℕ) := by gcongr
      _ = (N + 1) * ((T0.card ^ N : ℕ) : ℝ) := by push_cast; ring
      _ ≤ _ := by gcongr
