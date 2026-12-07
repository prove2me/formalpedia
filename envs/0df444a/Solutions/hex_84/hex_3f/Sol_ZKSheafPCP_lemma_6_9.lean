-- Prove2me | solution 1 for ZKSheafPCP.lemma_6_9
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:53:54.674905+00:00
-- url     : https://prove2.me/submissions/8cc1dc42-18c2-4652-93fb-4f0d883cd30b

import Mathlib
import Definitions.hex_57.hex_f9.Def_ZKSheafPCP_simLaw

set_option autoImplicit false

open Classical

namespace ZK69
open ZKSheafPCP

variable {F D : Type} [Field F] [Fintype F] [Fintype D]

lemma restr_add (S : Finset D) (a b : D → F) : restr S (a + b) = restr S a + restr S b := by
  funext x; simp only [restr, Pi.add_apply]; split_ifs <;> simp

lemma restr_sub (S : Finset D) (a b : D → F) : restr S (a - b) = restr S a - restr S b := by
  funext x; simp only [restr, Pi.sub_apply]; split_ifs <;> simp

lemma restr_zero (S : Finset D) : restr S (0 : D → F) = 0 := by
  funext x; simp [restr]

lemma restr_restr {S T : Finset D} (h : S ⊆ T) (a : D → F) : restr S (restr T a) = restr S a := by
  funext x; simp only [restr]; split_ifs with h1 h2 <;> first | rfl | exact absurd (h h1) h2

lemma supp_mono {U V : Finset (Finset D)} (h : U ⊆ V) : supp U ⊆ supp V := by
  intro x hx; simp only [supp, Finset.mem_biUnion, id] at hx ⊢
  obtain ⟨τ, hτ, hx⟩ := hx; exact ⟨τ, h hτ, hx⟩

lemma mem_supp {U : Finset (Finset D)} {τ : Finset D} (hτ : τ ∈ U) : τ ⊆ supp U := by
  intro x hx; simp only [supp, Finset.mem_biUnion, id]; exact ⟨τ, hτ, hx⟩

variable (𝓕 : LocalCodes F D)

lemma sections_add (U : Finset (Finset D)) (a b : D → F) (ha : a ∈ 𝓕.sections U)
    (hb : b ∈ 𝓕.sections U) : a + b ∈ 𝓕.sections U :=
  ⟨fun x hx => by simp [ha.1 x hx, hb.1 x hx],
   fun τ hτ => by rw [restr_add]; exact Submodule.add_mem _ (ha.2 τ hτ) (hb.2 τ hτ)⟩

lemma sections_sub (U : Finset (Finset D)) (a b : D → F) (ha : a ∈ 𝓕.sections U)
    (hb : b ∈ 𝓕.sections U) : a - b ∈ 𝓕.sections U :=
  ⟨fun x hx => by simp [ha.1 x hx, hb.1 x hx],
   fun τ hτ => by rw [restr_sub]; exact Submodule.sub_mem _ (ha.2 τ hτ) (hb.2 τ hτ)⟩

/-- Restricting a section to a smaller upper family. -/
lemma sections_restr {U V : Finset (Finset D)} (hUV : U ⊆ V) (g : D → F) (hg : g ∈ 𝓕.sections V) :
    restr (supp U) g ∈ 𝓕.sections U :=
  ⟨fun x hx => by simp [restr, hx],
   fun τ hτ => by rw [restr_restr (mem_supp hτ)]; exact hg.2 τ (hUV hτ)⟩

lemma relSections_restr (W : Finset (Finset D)) (d : D → F) {U V : Finset (Finset D)} (hUV : U ⊆ V)
    (g : D → F) (hg : g ∈ 𝓕.relSections W d V) : restr (supp U) g ∈ 𝓕.relSections W d U := by
  refine ⟨sections_restr 𝓕 hUV g hg.1, ?_⟩
  have h1 : supp U ∩ supp W ⊆ supp V ∩ supp W :=
    Finset.inter_subset_inter_right (supp_mono hUV)
  rw [restr_restr (h1.trans Finset.inter_subset_left |>.trans le_rfl |> fun h => ?_)]
  · have := congrArg (restr (supp U ∩ supp W)) hg.2
    rwa [restr_restr h1, restr_restr h1] at this
  · exact Finset.inter_subset_left

lemma map_unif_toReal {α β : Type} [Fintype α] (s : Finset α) (hs : s.Nonempty)
    (φ : α → β) (b : β) :
    (((PMF.uniformOfFinset s hs).map φ) b).toReal = ((s.filter fun a => φ a = b).card : ℝ) / s.card := by
  rw [PMF.map_apply, tsum_fintype]
  have : ∀ a, (if b = φ a then (PMF.uniformOfFinset s hs) a else 0) =
      if a ∈ s.filter (fun a => φ a = b) then ((s.card : ENNReal))⁻¹ else 0 := by
    intro a
    by_cases h1 : a ∈ s <;> by_cases h2 : φ a = b <;>
      simp [PMF.uniformOfFinset_apply, Finset.mem_filter, h1, h2, eq_comm]
  simp only [this]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  simp [div_eq_mul_inv]

theorem main (PP : CodedSpace D) (σ : Finset D) (q : ℕ)
    (S : Finset (Finset D)) (hS : ∀ c ∈ 𝓕.code σ, 𝓕.IsRelKExtendableCover PP q (PP.geq σ) c S)
    (c : D → F) (hc : c ∈ 𝓕.code σ) (Q : Finset (Finset D)) (hQ : Q ⊆ S) (hQq : Q.card < q)
    (ρ : Finset D) (hρ : ρ ∈ S) (f : D → F) (hf : f ∈ 𝓕.relSections (PP.geq σ) c (PP.closure Q))
    (πs : D → F) :
    ((simLaw 𝓕 PP σ c f Q ρ) πs).toReal = encCond 𝓕 PP σ c f Q ρ πs := by
  set W := PP.geq σ with hW
  set A := PP.closure Q with hA
  have hcov := hS c hc
  have hSP : S ⊆ PP.P := hcov.1.1
  have hρP : ρ ∈ PP.P := hSP hρ
  have hAP : A ⊆ PP.P := Finset.filter_subset _ _
  have hfA : restr (supp A) f = f := by
    funext x; simp only [restr]; split_ifs with h
    · rfl
    · exact (hf.1.1 x h).symm
  have hext := hcov.2
  set Gf := Finset.univ.filter fun g : D → F =>
    g ∈ 𝓕.relSections W c PP.P ∧ restr (supp A) g = restr (supp A) f with hGf
  obtain ⟨g0, hg0, hg0f⟩ := hext Q hQ hQq.le f hf
  have hg0G : g0 ∈ Gf := by
    simp only [hGf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hg0, by rw [hg0f, hfA]⟩
  have hGne : Gf.Nonempty := ⟨g0, hg0G⟩
  have hGpos : (0 : ℝ) < Gf.card := by exact_mod_cast Finset.card_pos.2 hGne
  by_cases hρQ : ρ ∈ Q
  · have hρA : ρ ⊆ supp A := mem_supp (by
      simp only [hA, CodedSpace.closure, Finset.mem_filter]; exact ⟨hρP, ρ, hρQ, subset_refl _⟩)
    have hres : ∀ g, restr (supp A) g = restr (supp A) f → restr ρ g = restr ρ f := by
      intro g hg
      rw [← restr_restr hρA g, hg, restr_restr hρA]
    simp only [simLaw, if_pos hρQ, PMF.pure_apply, encCond]
    by_cases hπ : πs = restr ρ f
    · rw [if_pos hπ]
      have : (Finset.univ.filter fun g : D → F => g ∈ 𝓕.relSections W c PP.P ∧ restr ρ g = πs ∧
          restr (supp A) g = restr (supp A) f) = Gf := by
        ext g; simp only [hGf, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨h1, by rw [hres g h3, hπ], h3⟩
      rw [this, ← hGf, div_self hGpos.ne']; simp
    · rw [if_neg hπ]
      have : (Finset.univ.filter fun g : D → F => g ∈ 𝓕.relSections W c PP.P ∧ restr ρ g = πs ∧
          restr (supp A) g = restr (supp A) f) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro g - ⟨_, h2, h3⟩
        exact hπ (h2 ▸ hres g h3)
      rw [this]; simp
  · set Astar := A ∪ PP.geq ρ with hAstar
    have hAsP : Astar ⊆ PP.P := Finset.union_subset hAP (Finset.filter_subset _ _)
    have hAAs : supp A ⊆ supp Astar := supp_mono Finset.subset_union_left
    have hρAs : ρ ⊆ supp Astar := mem_supp (Finset.mem_union_right _ (by
      simp only [CodedSpace.geq, Finset.mem_filter]; exact ⟨hρP, subset_refl _⟩))
    have hclos : PP.closure (insert ρ Q) = Astar := by
      ext τ
      simp only [hAstar, hA, CodedSpace.closure, CodedSpace.geq, Finset.mem_filter,
        Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro ⟨hτ, σ', hσ' | hσ', hτσ⟩
        · subst hσ'; exact Or.inr ⟨hτ, hτσ⟩
        · exact Or.inl ⟨hτ, σ', hσ', hτσ⟩
      · rintro (⟨hτ, σ', hσ', hτσ⟩ | ⟨hτ, hτρ⟩)
        · exact ⟨hτ, σ', Or.inr hσ', hτσ⟩
        · exact ⟨hτ, ρ, Or.inl rfl, hτρ⟩
    have hextAs : 𝓕.RelGloballyExtendable PP W c Astar := by
      rw [← hclos]
      exact hext _ (Finset.insert_subset hρ hQ)
        ((Finset.card_insert_le _ _).trans (by omega))
    set Hf := Finset.univ.filter fun h : D → F =>
      h ∈ 𝓕.relSections W c Astar ∧ restr (supp A) h = restr (supp A) f with hHf
    set Φ : (D → F) → (D → F) := fun g => restr (supp Astar) g with hΦ
    have hΦH : ∀ g ∈ Gf, Φ g ∈ Hf := by
      intro g hg
      simp only [hGf, hHf, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact ⟨relSections_restr 𝓕 W c hAsP g hg.1, by rw [hΦ, restr_restr hAAs, hg.2]⟩
    set X := supp PP.P ∩ supp W with hX
    set K := Finset.univ.filter fun k : D → F =>
      k ∈ 𝓕.sections PP.P ∧ restr X k = 0 ∧ restr (supp Astar) k = 0 with hK
    have hfib : ∀ h ∈ Hf, (Gf.filter fun g => Φ g = h).card = K.card := by
      intro h hh
      simp only [hHf, Finset.mem_filter, Finset.mem_univ, true_and] at hh
      obtain ⟨g1, hg1, hg1h⟩ := hextAs h hh.1
      have hg1A : restr (supp A) g1 = restr (supp A) f := by
        rw [← restr_restr hAAs g1, hg1h, hh.2]
      symm
      refine Finset.card_nbij' (fun k => g1 + k) (fun g => g - g1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [hK, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hk
        simp only [hGf, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_setOf_eq]
        have hkA : restr (supp A) k = 0 := by rw [← restr_restr hAAs k, hk.2.2, restr_zero]
        refine ⟨⟨⟨sections_add 𝓕 _ _ _ hg1.1 hk.1, ?_⟩, ?_⟩, ?_⟩
        · rw [restr_add, hk.2.1, add_zero]; exact hg1.2
        · rw [restr_add, hkA, add_zero, hg1A]
        · simp only [hΦ]; rw [restr_add, hk.2.2, add_zero, hg1h]
      · intro g hg
        simp only [hGf, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_setOf_eq] at hg
        simp only [hK, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
        refine ⟨sections_sub 𝓕 _ _ _ hg.1.1.1 hg1.1, ?_, ?_⟩
        · rw [restr_sub, hg.1.1.2, hg1.2, sub_self]
        · rw [restr_sub]; simp only [hΦ] at hg; rw [hg.2, hg1h, sub_self]
      · intro k _; simp
      · intro g _; simp
    have hcount : ∀ T ⊆ Hf, (Gf.filter fun g => Φ g ∈ T).card = K.card * T.card := by
      intro T hT
      rw [Finset.card_eq_sum_card_fiberwise (f := Φ) (s := Gf.filter fun g => Φ g ∈ T) (t := T)
        (fun g hg => (Finset.mem_filter.1 hg).2)]
      rw [Finset.sum_congr rfl fun h hh => ?_, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [Finset.filter_filter]
      have : (Gf.filter fun g => Φ g ∈ T ∧ Φ g = h) = Gf.filter fun g => Φ g = h := by
        refine Finset.filter_congr fun g _ => ⟨fun h' => h'.2, fun h' => ⟨h' ▸ hh, h'⟩⟩
      rw [this, hfib h (hT hh)]
    have hKpos : (0 : ℝ) < K.card := by
      have : (0 : D → F) ∈ K := by
        simp only [hK, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨fun _ _ => rfl, fun τ _ => by rw [restr_zero]; exact Submodule.zero_mem _⟩,
          restr_zero _, restr_zero _⟩
      exact_mod_cast Finset.card_pos.2 ⟨_, this⟩
    have hG : Gf.card = K.card * Hf.card := by
      rw [← hcount Hf subset_rfl]
      congr 1; exact (Finset.filter_true_of_mem hΦH).symm
    set Hπ := Hf.filter fun h => restr ρ h = πs with hHπ
    have hN : (Finset.univ.filter fun g : D → F => g ∈ 𝓕.relSections W c PP.P ∧ restr ρ g = πs ∧
        restr (supp A) g = restr (supp A) f).card = K.card * Hπ.card := by
      rw [← hcount Hπ (Finset.filter_subset _ _)]
      congr 1
      ext g
      simp only [hGf, hHπ, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨h1, h3⟩, hΦH g (by simp [hGf, h1, h3]), ?_⟩
        simp only [hΦ]; rw [restr_restr hρAs, h2]
      · rintro ⟨⟨h1, h3⟩, _, h2⟩
        simp only [hΦ] at h2; rw [restr_restr hρAs] at h2
        exact ⟨h1, h2, h3⟩
    have hHne : Hf.Nonempty := ⟨Φ g0, hΦH g0 hg0G⟩
    simp only [simLaw, if_neg hρQ, encCond]
    rw [show (uniformOn 0 (Finset.univ.filter fun g : D → F =>
        g ∈ 𝓕.relSections (PP.geq σ) c (PP.closure Q ∪ PP.geq ρ) ∧
        restr (supp (PP.closure Q)) g = restr (supp (PP.closure Q)) f)) =
        PMF.uniformOfFinset Hf hHne by
          simp only [uniformOn]
          split_ifs with hne
          · rfl
          · exact absurd hHne hne]
    rw [map_unif_toReal, hN, ← hGf, hG]
    push_cast
    rw [mul_div_mul_left _ _ hKpos.ne', hHπ]
    congr 3
    ext a; simp only [Finset.mem_filter]

end ZK69

open ZKSheafPCP in
theorem solution {F D : Type} [Field F] [Fintype F] [Fintype D] (PP : CodedSpace D) (𝓕 : LocalCodes F D)
    (h𝓕 : 𝓕.IsSheaf PP) (σ : Finset D) (hσ : σ ∈ PP.P) (q : ℕ) (S : Finset (Finset D))
    (hS : ∀ c ∈ 𝓕.code σ, 𝓕.IsRelKExtendableCover PP q (PP.geq σ) c S)
    (c : D → F) (hc : c ∈ 𝓕.code σ) (Q : Finset (Finset D)) (hQ : Q ⊆ S) (hQq : Q.card < q)
    (ρ : Finset D) (hρ : ρ ∈ S) (f : D → F) (hf : f ∈ 𝓕.relSections (PP.geq σ) c (PP.closure Q))
    (πs : D → F) :
    ((simLaw 𝓕 PP σ c f Q ρ) πs).toReal = encCond 𝓕 PP σ c f Q ρ πs :=
  ZK69.main 𝓕 PP σ q S hS c hc Q hQ hQq ρ hρ f hf πs
