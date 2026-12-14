-- Prove2me | solution 1 for HDXNbhdPCP.Main.corollary_6_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:49:05.256639+00:00
-- url     : https://prove2.me/submissions/fa5831ea-eaa7-4b85-b632-368660d2d768

import Mathlib
import Definitions.hex_94.hex_98.Def_HDXNbhdPCP_Main_Complex
import Definitions.hex_99.hex_6d.Def_HDXNbhdPCP_Main_Building

open HDXNbhdPCP.Main

namespace P2M_572d45a6

open Module Classical

variable {K : Type} [Field K] [Fintype K]

/-- the lines (1-dimensional subspaces) contained in `W` -/
noncomputable def linesIn (n : ℕ) (W : Submodule K (Fin n → K)) :
    Finset (Submodule K (Fin n → K)) :=
  Finset.univ.filter (fun ℓ => finrank K ℓ = 1 ∧ ℓ ≤ W)

lemma mem_linesIn {n : ℕ} {W ℓ : Submodule K (Fin n → K)} :
    ℓ ∈ linesIn n W ↔ finrank K ℓ = 1 ∧ ℓ ≤ W := by
  simp [linesIn]

lemma card_submodule_eq (n : ℕ) (W : Submodule K (Fin n → K)) :
    (Finset.univ.filter (fun v : Fin n → K => v ∈ W)).card = Fintype.card K ^ finrank K W := by
  rw [← Module.card_eq_pow_finrank (K := K) (V := W), Fintype.card_subtype]

lemma card_linesIn (n : ℕ) (W : Submodule K (Fin n → K)) :
    (linesIn n W).card * (Fintype.card K - 1) = Fintype.card K ^ finrank K W - 1 := by
  set S : Finset (Fin n → K) := (Finset.univ.filter (fun v => v ∈ W)).erase 0 with hS
  have hScard : S.card = Fintype.card K ^ finrank K W - 1 := by
    rw [hS, Finset.card_erase_of_mem (by simp), card_submodule_eq]
  have hmaps : ∀ v ∈ S, (K ∙ v) ∈ linesIn n W := by
    intro v hv
    rw [hS, Finset.mem_erase, Finset.mem_filter] at hv
    rw [mem_linesIn]
    exact ⟨finrank_span_singleton hv.1, (Submodule.span_singleton_le_iff_mem _ _).mpr hv.2.2⟩
  have hfib : ∀ ℓ ∈ linesIn n W, (S.filter (fun v => K ∙ v = ℓ)).card = Fintype.card K - 1 := by
    intro ℓ hℓ
    rw [mem_linesIn] at hℓ
    have : S.filter (fun v => K ∙ v = ℓ) = (Finset.univ.filter (fun v => v ∈ ℓ)).erase 0 := by
      ext v
      simp only [hS, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hv0, _⟩, hvℓ⟩
        exact ⟨hv0, hvℓ ▸ Submodule.mem_span_singleton_self v⟩
      · rintro ⟨hv0, hvℓ⟩
        refine ⟨⟨hv0, hℓ.2 hvℓ⟩, ?_⟩
        apply Submodule.eq_of_le_of_finrank_eq
        · exact (Submodule.span_singleton_le_iff_mem _ _).mpr hvℓ
        · rw [finrank_span_singleton hv0, hℓ.1]
    rw [this, Finset.card_erase_of_mem (by simp), card_submodule_eq, hℓ.1, pow_one]
  rw [← hScard, Finset.card_eq_sum_card_fiberwise (fun v hv => hmaps v hv),
    Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

lemma exists_equiv_map_line (n : ℕ) (ℓ ℓ' : Submodule K (Fin n → K)) (h : finrank K ℓ = 1)
    (h' : finrank K ℓ' = 1) :
    ∃ g : (Fin n → K) ≃ₗ[K] (Fin n → K), ℓ.map (g : (Fin n → K) →ₗ[K] (Fin n → K)) = ℓ' := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl ℓ
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl ℓ'
  have hfC : finrank K C = finrank K C' := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hC
    have h2 := Submodule.finrank_add_eq_of_isCompl hC'
    omega
  let e1 : ℓ ≃ₗ[K] ℓ' := LinearEquiv.ofFinrankEq ℓ ℓ' (h.trans h'.symm)
  let e2 : C ≃ₗ[K] C' := LinearEquiv.ofFinrankEq C C' hfC
  let g : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    ((Submodule.prodEquivOfIsCompl ℓ C hC).symm.trans (e1.prodCongr e2)).trans
      (Submodule.prodEquivOfIsCompl ℓ' C' hC')
  refine ⟨g, ?_⟩
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x, hx, rfl⟩
    have h1 : (Submodule.prodEquivOfIsCompl ℓ C hC).symm x = ((⟨x, hx⟩ : ℓ), (0 : C)) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left ℓ C hC ⟨x, hx⟩
    show g x ∈ ℓ'
    simp only [g, LinearEquiv.trans_apply, h1, LinearEquiv.prodCongr_apply, map_zero,
      Submodule.coe_prodEquivOfIsCompl', Submodule.coe_zero, add_zero]
    exact (e1 ⟨x, hx⟩).2
  · rw [LinearEquiv.finrank_map_eq, h, h']

lemma card_flags_line_le (n : ℕ) (i : BColor n) (ℓ ℓ' : Submodule K (Fin n → K))
    (h : finrank K ℓ = 1) (h' : finrank K ℓ' = 1) :
    ((maxFlags K n).filter (fun F => ℓ ≤ F i)).card ≤
      ((maxFlags K n).filter (fun F => ℓ' ≤ F i)).card := by
  obtain ⟨g, hg⟩ := exists_equiv_map_line n ℓ ℓ' h h'
  apply Finset.card_le_card_of_injOn (fun F j => (F j).map (g : (Fin n → K) →ₗ[K] (Fin n → K)))
  · intro F hF
    rw [Finset.mem_coe, Finset.mem_filter, maxFlags, Finset.mem_filter] at hF
    rw [Finset.mem_coe, Finset.mem_filter, maxFlags, Finset.mem_filter]
    obtain ⟨⟨_, hrank, hmono⟩, hl⟩ := hF
    refine ⟨⟨Finset.mem_univ _, fun j => ?_, fun j k hjk => Submodule.map_mono (hmono j k hjk)⟩, ?_⟩
    · rw [LinearEquiv.finrank_map_eq, hrank]
    · rw [← hg]; exact Submodule.map_mono hl
  · intro F1 _ F2 _ heq
    funext j
    exact Submodule.map_injective_of_injective g.injective (congrFun heq j)

lemma card_bad_le (n : ℕ) (i : BColor n) (E' : Submodule K (Fin n → K))
    (hE' : finrank K E' = n - i.1) :
    ((maxFlags K n).filter (fun F => F i ⊓ E' ≠ ⊥)).card * (Fintype.card K - 1) ≤
      (maxFlags K n).card := by
  set q := Fintype.card K with hq
  set M := maxFlags K n with hM
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hi := Finset.mem_Ioo.mp i.2
  have hfinV : finrank K (Fin n → K) = n := Module.finrank_fin_fun K
  obtain ⟨v₀, hv₀⟩ : ∃ v : Fin n → K, v ≠ 0 :=
    ⟨fun _ => 1, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩
  have hℓ₀ : finrank K (K ∙ v₀) = 1 := finrank_span_singleton hv₀
  set c := (M.filter (fun F => (K ∙ v₀) ≤ F i)).card with hcdef
  have hc : ∀ ℓ : Submodule K (Fin n → K), finrank K ℓ = 1 →
      (M.filter (fun F => ℓ ≤ F i)).card = c := fun ℓ hℓ =>
    le_antisymm (card_flags_line_le n i ℓ _ hℓ hℓ₀) (card_flags_line_le n i _ ℓ hℓ₀ hℓ)
  -- double counting
  have hdc : (linesIn n (⊤ : Submodule K (Fin n → K))).card * c * (q - 1) = M.card * (q ^ i.1 - 1) := by
    have h1 : ∑ ℓ ∈ linesIn n (⊤ : Submodule K (Fin n → K)), (M.filter (fun F => ℓ ≤ F i)).card =
        ∑ F ∈ M, ((linesIn n (⊤ : Submodule K (Fin n → K))).filter (fun ℓ => ℓ ≤ F i)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have h2 : ∑ ℓ ∈ linesIn n (⊤ : Submodule K (Fin n → K)), (M.filter (fun F => ℓ ≤ F i)).card = (linesIn n (⊤ : Submodule K (Fin n → K))).card * c := by
      rw [Finset.sum_congr rfl (fun ℓ hℓ => hc ℓ (mem_linesIn.mp hℓ).1), Finset.sum_const,
        smul_eq_mul]
    have h3 : ∀ F ∈ M, ((linesIn n (⊤ : Submodule K (Fin n → K))).filter (fun ℓ => ℓ ≤ F i)) = linesIn n (F i) := by
      intro F _
      ext ℓ
      simp only [Finset.mem_filter, mem_linesIn, le_top, and_true]
    have h4 : ∀ F ∈ M, ((linesIn n (⊤ : Submodule K (Fin n → K))).filter (fun ℓ => ℓ ≤ F i)).card * (q - 1) = q ^ i.1 - 1 := by
      intro F hF
      rw [h3 F hF, card_linesIn]
      rw [hM, maxFlags, Finset.mem_filter] at hF
      rw [hF.2.1 i]
    rw [← h2, h1, Finset.sum_mul, Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul]
  -- union bound
  have hub : (M.filter (fun F => F i ⊓ E' ≠ ⊥)).card ≤ (linesIn n E').card * c := by
    have hsub : M.filter (fun F => F i ⊓ E' ≠ ⊥) ⊆
        (linesIn n E').biUnion (fun ℓ => M.filter (fun F => ℓ ≤ F i)) := by
      intro F hF
      rw [Finset.mem_filter] at hF
      obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hF.2
      rw [Finset.mem_biUnion]
      refine ⟨K ∙ x, mem_linesIn.mpr ⟨finrank_span_singleton hx0, ?_⟩,
        Finset.mem_filter.mpr ⟨hF.1, ?_⟩⟩
      · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.mem_inf.mp hx).2
      · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.mem_inf.mp hx).1
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ ℓ ∈ linesIn n E', (M.filter (fun F => ℓ ≤ F i)).card := Finset.card_biUnion_le
      _ = (linesIn n E').card * c := by
        rw [Finset.sum_congr rfl (fun ℓ hℓ => hc ℓ (mem_linesIn.mp hℓ).1), Finset.sum_const,
          smul_eq_mul]
  -- line counts
  have hLtop := card_linesIn n (⊤ : Submodule K (Fin n → K))
  rw [finrank_top, hfinV] at hLtop
  have hLE := card_linesIn n E'
  rw [hE'] at hLE
  -- arithmetic
  have hqn : q ^ n = q ^ (n - i.1) * q ^ i.1 := by
    rw [← pow_add]; congr 1; omega
  have hA : 1 ≤ q ^ (n - i.1) := Nat.one_le_pow _ _ (by omega)
  have hB : 1 ≤ q ^ i.1 := Nat.one_le_pow _ _ (by omega)
  have hprod : (q ^ (n - i.1) - 1) * (q ^ i.1 - 1) ≤ q ^ n - 1 := by
    rw [hqn]
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hA
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hB
    rw [ha, hb, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    have : (1 + a) * (1 + b) = a * b + a + b + 1 := by ring
    rw [this]
    omega
  have hpos : 0 < q ^ n - 1 := by
    have : q ≤ q ^ n := Nat.le_self_pow (by omega) q
    omega
  have key : (M.filter (fun F => F i ⊓ E' ≠ ⊥)).card * (q - 1) * (q ^ n - 1) ≤
      M.card * (q ^ n - 1) := by
    calc (M.filter (fun F => F i ⊓ E' ≠ ⊥)).card * (q - 1) * (q ^ n - 1)
        ≤ (linesIn n E').card * c * (q - 1) * (q ^ n - 1) := by gcongr
      _ = ((linesIn n E').card * (q - 1)) * ((linesIn n (⊤ : Submodule K (Fin n → K))).card * c * (q - 1)) := by
          rw [← hLtop]; ring
      _ = (q ^ (n - i.1) - 1) * (M.card * (q ^ i.1 - 1)) := by rw [hLE, hdc]
      _ = M.card * ((q ^ (n - i.1) - 1) * (q ^ i.1 - 1)) := by ring
      _ ≤ M.card * (q ^ n - 1) := Nat.mul_le_mul_left _ hprod
  exact Nat.le_of_mul_le_mul_right key hpos


/-- Extension of a (partial) flag indexed by colours to all natural numbers. -/
noncomputable def extFlag (n : ℕ) (X : BColor n → Submodule K (Fin n → K)) (k : ℕ) :
    Submodule K (Fin n → K) :=
  if h : k ∈ Finset.Ioo 0 n then X ⟨k, h⟩ else if k = 0 then ⊥ else ⊤

lemma extFlag_zero (n : ℕ) (X : BColor n → Submodule K (Fin n → K)) : extFlag n X 0 = ⊥ := by
  have h : (0 : ℕ) ∉ Finset.Ioo 0 n := by simp
  rw [extFlag, dif_neg h, if_pos rfl]

lemma extFlag_of_mem (n : ℕ) (X : BColor n → Submodule K (Fin n → K)) (k : ℕ)
    (h : k ∈ Finset.Ioo 0 n) : extFlag n X k = X ⟨k, h⟩ := by
  rw [extFlag, dif_pos h]

lemma extFlag_of_ge (n : ℕ) (X : BColor n → Submodule K (Fin n → K)) (k : ℕ)
    (hk : n ≤ k) (hk0 : k ≠ 0) : extFlag n X k = ⊤ := by
  have h : k ∉ Finset.Ioo 0 n := by
    rw [Finset.mem_Ioo]; omega
  rw [extFlag, dif_neg h, if_neg hk0]

lemma extFlag_comp (n : ℕ) (X : BColor n → Submodule K (Fin n → K)) (i : BColor n) :
    extFlag n X (n - i.1) = X i.comp := by
  have h : n - i.1 ∈ Finset.Ioo 0 n := (i.comp).2
  rw [extFlag_of_mem n X _ h]
  rfl

lemma finrank_extFlag (n : ℕ) (X : BColor n → Submodule K (Fin n → K)) (hX : IsMaxFlag K X)
    (k : ℕ) (hk : k ≤ n) : finrank K (extFlag n X k) = k := by
  by_cases h : k ∈ Finset.Ioo 0 n
  · rw [extFlag_of_mem n X k h, hX.1]
  · by_cases hk0 : k = 0
    · subst hk0; rw [extFlag_zero, finrank_bot]
    · have hkn : k = n := by
        rw [Finset.mem_Ioo] at h; omega
      rw [extFlag_of_ge n X k (by omega) hk0, finrank_top, Module.finrank_fin_fun, hkn]

lemma extFlag_mono (n : ℕ) (X : BColor n → Submodule K (Fin n → K)) (hX : IsMaxFlag K X)
    (j k : ℕ) (hjk : j ≤ k) : extFlag n X j ≤ extFlag n X k := by
  by_cases hj0 : j = 0
  · subst hj0; rw [extFlag_zero]; exact bot_le
  by_cases hk : k ∈ Finset.Ioo 0 n
  · have hj : j ∈ Finset.Ioo 0 n := by
      rw [Finset.mem_Ioo] at hk ⊢; omega
    rw [extFlag_of_mem n X j hj, extFlag_of_mem n X k hk]
    exact hX.2 _ _ hjk
  · have hk' : n ≤ k := by
      rw [Finset.mem_Ioo] at hk; omega
    rw [extFlag_of_ge n X k hk' (by omega)]
    exact le_top

/-- The dimensions where the flag is prescribed: the colours of `I`, together with `n`. -/
def InI (n : ℕ) (I : Finset (BColor n)) (k : ℕ) : Prop :=
  k = n ∨ ∃ h : k ∈ Finset.Ioo 0 n, (⟨k, h⟩ : BColor n) ∈ I

lemma InI_le {n : ℕ} {I : Finset (BColor n)} {k : ℕ} (h : InI n I k) : k ≤ n := by
  rcases h with h | ⟨h, _⟩
  · omega
  · exact (Finset.mem_Ioo.mp h).2.le

lemma opp_of_InI (n : ℕ) (E F : BColor n → Submodule K (Fin n → K)) (I : Finset (BColor n))
    (hFI : ∀ i ∈ I, F i ⊓ E i.comp = ⊥) (k : ℕ) (hk : InI n I k) :
    extFlag n F k ⊓ extFlag n E (n - k) = ⊥ := by
  rcases hk with hk | ⟨h, hI⟩
  · rw [hk, Nat.sub_self, extFlag_zero, inf_bot_eq]
  · rw [extFlag_of_mem n F k h]
    have hc : extFlag n E (n - k) = E (BColor.comp (⟨k, h⟩ : BColor n)) := extFlag_comp n E ⟨k, h⟩
    rw [hc]
    exact hFI _ hI

/-- A maximal flag which is opposite to `E` in the colours of `I` can be modified outside `I`
to become opposite to `E` in all colours. -/
lemma exists_opposite_extension (n : ℕ) (E : BColor n → Submodule K (Fin n → K))
    (hE : IsMaxFlag K E) (I : Finset (BColor n)) (F : BColor n → Submodule K (Fin n → K))
    (hF : IsMaxFlag K F) (hFI : ∀ i ∈ I, F i ⊓ E i.comp = ⊥) :
    ∃ F' : BColor n → Submodule K (Fin n → K), IsMaxFlag K F' ∧ (∀ i, F' i ⊓ E i.comp = ⊥) ∧
      ∀ i ∈ I, F' i = F i := by
  have key : ∀ m, m ≤ n → ∃ G : ℕ → Submodule K (Fin n → K),
      (∀ k ≤ m, finrank K (G k) = k) ∧ (∀ k < m, G k ≤ G (k + 1)) ∧
      (∀ k ≤ m, InI n I k → G k = extFlag n F k) ∧
      (∀ k ≤ m, G k ⊓ extFlag n E (n - k) = ⊥) ∧
      (∀ b, InI n I b → m ≤ b → G m ≤ extFlag n F b) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ => ⊥, ?_, ?_, ?_, ?_, ?_⟩
      · intro k hk
        rw [Nat.le_zero.mp hk]
        exact finrank_bot K (Fin n → K)
      · intro k hk; omega
      · intro k hk _
        rw [Nat.le_zero.mp hk, extFlag_zero]
      · intro k _; exact bot_inf_eq _
      · intro b _ _; exact bot_le
    | succ m ih =>
      intro hm
      obtain ⟨G, h1, h2, h3, h4, h5⟩ := ih (by omega)
      -- general extension step: given a suitable `W`, extend `G`
      have extend : ∀ W : Submodule K (Fin n → K), finrank K W = m + 1 → G m ≤ W →
          (InI n I (m + 1) → W = extFlag n F (m + 1)) →
          W ⊓ extFlag n E (n - (m + 1)) = ⊥ →
          (∀ b, InI n I b → m + 1 ≤ b → W ≤ extFlag n F b) →
          ∃ G' : ℕ → Submodule K (Fin n → K),
            (∀ k ≤ m + 1, finrank K (G' k) = k) ∧ (∀ k < m + 1, G' k ≤ G' (k + 1)) ∧
            (∀ k ≤ m + 1, InI n I k → G' k = extFlag n F k) ∧
            (∀ k ≤ m + 1, G' k ⊓ extFlag n E (n - k) = ⊥) ∧
            (∀ b, InI n I b → m + 1 ≤ b → G' (m + 1) ≤ extFlag n F b) := by
        intro W hW1 hW2 hW3 hW4 hW5
        obtain ⟨G', hG'1, hG'2⟩ : ∃ G' : ℕ → Submodule K (Fin n → K),
            (∀ k ≤ m, G' k = G k) ∧ G' (m + 1) = W :=
          ⟨fun k => if k ≤ m then G k else W, fun k hk => if_pos hk, if_neg (by omega)⟩
        refine ⟨G', ?_, ?_, ?_, ?_, ?_⟩
        · intro k hk
          by_cases hkm : k ≤ m
          · rw [hG'1 k hkm]; exact h1 k hkm
          · have : k = m + 1 := by omega
            rw [this, hG'2]; exact hW1
        · intro k hk
          by_cases hkm : k + 1 ≤ m
          · rw [hG'1 k (by omega), hG'1 (k + 1) hkm]; exact h2 k (by omega)
          · have hk' : k = m := by omega
            rw [hk', hG'1 m le_rfl, hG'2]
            exact hW2
        · intro k hk hkI
          by_cases hkm : k ≤ m
          · rw [hG'1 k hkm]; exact h3 k hkm hkI
          · have : k = m + 1 := by omega
            subst this
            rw [hG'2]
            exact hW3 hkI
        · intro k hk
          by_cases hkm : k ≤ m
          · rw [hG'1 k hkm]; exact h4 k hkm
          · have : k = m + 1 := by omega
            rw [this, hG'2]; exact hW4
        · intro b hb hmb
          rw [hG'2]
          exact hW5 b hb hmb
      by_cases hI : InI n I (m + 1)
      · refine extend (extFlag n F (m + 1)) (finrank_extFlag n F hF (m + 1) hm)
          (h5 (m + 1) hI (by omega)) (fun _ => rfl) (opp_of_InI n E F I hFI (m + 1) hI)
          (fun b _ hb => extFlag_mono n F hF _ _ hb)
      · have hex : ∃ b, InI n I b ∧ m + 1 ≤ b := ⟨n, Or.inl rfl, hm⟩
        obtain ⟨b₀, hb₀, hb₀min⟩ : ∃ b₀, (InI n I b₀ ∧ m + 1 ≤ b₀) ∧
            ∀ b, InI n I b → m + 1 ≤ b → b₀ ≤ b :=
          ⟨Nat.find hex, Nat.find_spec hex, fun b hb hmb => Nat.find_min' hex ⟨hb, hmb⟩⟩
        have hb₀n : b₀ ≤ n := InI_le hb₀.1
        have hfinV : finrank K (Fin n → K) = n := Module.finrank_fin_fun K
        -- `F_{b₀} + E_{n-m-1} = V`
        have hAB : extFlag n F b₀ ⊔ extFlag n E (n - (m + 1)) = ⊤ := by
          have hopp := opp_of_InI n E F I hFI b₀ hb₀.1
          have hle : extFlag n E (n - b₀) ≤ extFlag n E (n - (m + 1)) :=
            extFlag_mono n E hE _ _ (by omega)
          have hdim := Submodule.finrank_sup_add_finrank_inf_eq (extFlag n F b₀)
            (extFlag n E (n - b₀))
          rw [hopp, finrank_bot, add_zero, finrank_extFlag n F hF b₀ hb₀n,
            finrank_extFlag n E hE (n - b₀) (by omega)] at hdim
          have htop : extFlag n F b₀ ⊔ extFlag n E (n - b₀) = ⊤ := by
            apply Submodule.eq_top_of_finrank_eq
            rw [hdim, hfinV]; omega
          rw [eq_top_iff, ← htop]
          exact sup_le_sup_left hle _
        -- `G_m ∩ E_{n-m-1} = 0`
        have hGB : G m ⊓ extFlag n E (n - (m + 1)) = ⊥ := by
          rw [eq_bot_iff, ← h4 m le_rfl]
          exact inf_le_inf_left _ (extFlag_mono n E hE _ _ (by omega))
        have hGBdim : finrank K ↥(G m ⊔ extFlag n E (n - (m + 1))) + 1 = n := by
          have hdim := Submodule.finrank_sup_add_finrank_inf_eq (G m)
            (extFlag n E (n - (m + 1)))
          rw [hGB, finrank_bot, add_zero, h1 m le_rfl,
            finrank_extFlag n E hE _ (by omega)] at hdim
          omega
        have hnot : ¬ extFlag n F b₀ ≤ G m ⊔ extFlag n E (n - (m + 1)) := by
          intro hle
          have htop : G m ⊔ extFlag n E (n - (m + 1)) = ⊤ := by
            rw [eq_top_iff, ← hAB]
            exact sup_le hle le_sup_right
          rw [htop, finrank_top, hfinV] at hGBdim
          omega
        obtain ⟨x, hxA, hxGB⟩ := SetLike.not_le_iff_exists.mp hnot
        have hxG : x ∉ G m := fun h => hxGB (Submodule.mem_sup_left h)
        have hx0 : x ≠ 0 := fun h => hxG (h ▸ (G m).zero_mem)
        refine extend (G m ⊔ K ∙ x) ?_ le_sup_left (fun h => absurd h hI) ?_ ?_
        · have hdim := Submodule.finrank_sup_add_finrank_inf_eq (G m) (K ∙ x)
          have hdisj : G m ⊓ K ∙ x = ⊥ :=
            disjoint_iff.mp ((Submodule.disjoint_span_singleton' hx0).mpr hxG)
          rw [hdisj, finrank_bot, add_zero, h1 m le_rfl, finrank_span_singleton hx0] at hdim
          exact hdim
        · rw [eq_bot_iff]
          intro y hy
          rw [Submodule.mem_inf] at hy
          obtain ⟨hyW, hyB⟩ := hy
          obtain ⟨g, hg, z, hz, rfl⟩ := Submodule.mem_sup.mp hyW
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
          by_cases hc : c = 0
          · subst hc
            rw [zero_smul, add_zero] at hyB ⊢
            have hgm : g ∈ G m ⊓ extFlag n E (n - (m + 1)) := Submodule.mem_inf.mpr ⟨hg, hyB⟩
            rw [hGB] at hgm
            exact hgm
          · exfalso
            apply hxGB
            have hxeq : x = c⁻¹ • (g + c • x) - c⁻¹ • g := by
              rw [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]; abel
            rw [hxeq]
            exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.mem_sup_right hyB))
              (Submodule.smul_mem _ _ (Submodule.mem_sup_left hg))
        · intro b hb hmb
          apply sup_le (h5 b hb (by omega))
          rw [Submodule.span_singleton_le_iff_mem]
          exact extFlag_mono n F hF _ _ (hb₀min b hb hmb) hxA
  obtain ⟨G, h1, h2, h3, h4, _⟩ := key n le_rfl
  refine ⟨fun i => G i.1, ⟨fun i => h1 i.1 (Finset.mem_Ioo.mp i.2).2.le, ?_⟩, ?_, ?_⟩
  · intro i j hij
    have hmono : ∀ d, i.1 + d ≤ n → G i.1 ≤ G (i.1 + d) := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ihd =>
        intro hd
        exact (ihd (by omega)).trans (h2 (i.1 + d) (by omega))
    have hjn := (Finset.mem_Ioo.mp j.2).2
    have := hmono (j.1 - i.1) (by omega)
    rwa [Nat.add_sub_cancel' hij] at this
  · intro i
    have := h4 i.1 (Finset.mem_Ioo.mp i.2).2.le
    rw [extFlag_comp] at this
    exact this
  · intro i hi
    have := h3 i.1 (Finset.mem_Ioo.mp i.2).2.le (Or.inr ⟨i.2, hi⟩)
    show G i.1 = F i
    rw [this, extFlag_of_mem n F i.1 i.2]


lemma mem_image_any {α β : Type} (inst : DecidableEq β) (f : α → β) (s : Finset α) (b : β) :
    b ∈ @Finset.image α β inst f s ↔ ∃ a ∈ s, f a = b :=
  @Finset.mem_image α β inst f s b

lemma card_mul_le_sum_fiber {α β : Type} (M G : Finset α) (f : α → β)
    (t : Finset β) (inst : ∀ b : β, DecidablePred (fun a => f a = b))
    (hG : G ⊆ M) (hmaps : ∀ a ∈ G, f a ∈ t) (N : ℝ) (hN : 0 ≤ N) :
    (G.card : ℝ) / N ≤ ∑ b ∈ t, ∑ _a ∈ @Finset.filter α (fun a => f a = b) (inst b) M, 1 / N := by
  classical
  have hc : 0 ≤ 1 / N := by positivity
  calc (G.card : ℝ) / N = ∑ _a ∈ G, 1 / N := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ = ∑ b ∈ t, ∑ _a ∈ G.filter (fun a => f a = b), 1 / N := by
        convert (Finset.sum_fiberwise_of_maps_to hmaps (fun _ => 1 / N)).symm
    _ ≤ ∑ b ∈ t, ∑ _a ∈ @Finset.filter α (fun a => f a = b) (inst b) M, 1 / N := by
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro a ha
        rw [Finset.mem_filter] at ha ⊢
        exact ⟨hG ha.1, ha.2⟩
      · intro _ _ _; exact hc

lemma theta_ge_good (n : ℕ) (E : BColor n → Submodule K (Fin n → K)) (hE : IsMaxFlag K E)
    (I : Finset (BColor n)) :
    (((maxFlags K n).filter (fun F => ∀ i ∈ I, F i ⊓ E i.comp = ⊥)).card : ℝ) /
        (maxFlags K n).card ≤ thetaEmpty K n E I := by
  have hGM : (maxFlags K n).filter (fun F => ∀ i ∈ I, F i ⊓ E i.comp = ⊥) ⊆ maxFlags K n :=
    Finset.filter_subset _ _
  simp only [thetaEmpty, building, opposite, ColoredComplex.faceDist, FinDist.prob, FinDist.map,
    FinDist.uniform]
  refine card_mul_le_sum_fiber (maxFlags K n)
    ((maxFlags K n).filter (fun F => ∀ i ∈ I, F i ⊓ E i.comp = ⊥))
    (ColoredComplex.restrictTo I) _ _ hGM ?_ _ (by positivity)
  intro a ha
  rw [Finset.mem_filter] at ha ⊢
  have haM := ha.1
  rw [maxFlags, Finset.mem_filter] at haM
  obtain ⟨F', hF', hopp, hagree⟩ := exists_opposite_extension n E hE I a haM.2 ha.2
  refine ⟨(mem_image_any _ _ _ _).mpr ⟨a, ha.1, rfl⟩, ?_⟩
  refine (mem_image_any _ _ _ _).mpr ⟨F', ?_, ?_⟩
  · rw [Finset.mem_filter, maxFlags, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, hF'⟩, hopp⟩
  · funext i
    simp only [ColoredComplex.restrictTo]
    exact hagree i.1 i.2

end P2M_572d45a6

open P2M_572d45a6 in
theorem solution (K : Type) [Field K] [Fintype K] (n : ℕ)
    (E : BColor n → Submodule K (Fin n → K)) (hE : IsMaxFlag K E)
    (I : Finset (BColor n)) (hI : I.Nonempty) :
    thetaEmpty K n E I ≥ 1 - 2 * (I.card : ℝ) / (Fintype.card K : ℝ) := by
  classical
  set M := maxFlags K n with hM
  set q := Fintype.card K with hq
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hEM : E ∈ M := by
    rw [hM, maxFlags, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hE⟩
  have hNpos : 0 < M.card := Finset.card_pos.mpr ⟨E, hEM⟩
  set Good := M.filter (fun F => ∀ i ∈ I, F i ⊓ E i.comp = ⊥) with hGood
  set Bad := M.filter (fun F => ¬ ∀ i ∈ I, F i ⊓ E i.comp = ⊥) with hBad
  have hGB : Good.card + Bad.card = M.card := Finset.card_filter_add_card_filter_not _
  have hBad_le : Bad.card * (q - 1) ≤ I.card * M.card := by
    have h1 : Bad ⊆ I.biUnion (fun i => M.filter (fun F => F i ⊓ E i.comp ≠ ⊥)) := by
      intro F hF
      rw [hBad, Finset.mem_filter] at hF
      push Not at hF
      obtain ⟨hFM, i, hi, hne⟩ := hF
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hFM, hne⟩⟩
    have h2 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
    calc Bad.card * (q - 1)
        ≤ (∑ i ∈ I, (M.filter (fun F => F i ⊓ E i.comp ≠ ⊥)).card) * (q - 1) :=
          Nat.mul_le_mul_right _ h2
      _ = ∑ i ∈ I, (M.filter (fun F => F i ⊓ E i.comp ≠ ⊥)).card * (q - 1) := Finset.sum_mul _ _ _
      _ ≤ ∑ i ∈ I, M.card := Finset.sum_le_sum fun i _ => card_bad_le n i (E i.comp) (hE.1 i.comp)
      _ = I.card * M.card := by rw [Finset.sum_const, smul_eq_mul]
  have htheta := theta_ge_good n E hE I
  rw [← hM] at htheta
  -- arithmetic
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hNR : (0 : ℝ) < M.card := by exact_mod_cast hNpos
  have hGBR : (Good.card : ℝ) + Bad.card = M.card := by exact_mod_cast hGB
  have hBR : (Bad.card : ℝ) * (q - 1) ≤ I.card * M.card := by
    have : ((Bad.card * (q - 1) : ℕ) : ℝ) ≤ ((I.card * M.card : ℕ) : ℝ) := by exact_mod_cast hBad_le
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at this
    exact this
  have hkey : (1 - 2 * (I.card : ℝ) / q) * M.card ≤ Good.card := by
    have hb : (Bad.card : ℝ) * q ≤ 2 * I.card * M.card := by
      nlinarith [Nat.cast_nonneg (α := ℝ) Bad.card]
    rw [sub_mul, one_mul, div_mul_eq_mul_div, mul_assoc]
    have : (Bad.card : ℝ) ≤ 2 * (I.card * M.card) / q := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    linarith
  have : 1 - 2 * (I.card : ℝ) / q ≤ (Good.card : ℝ) / M.card := by
    rw [le_div_iff₀ hNR]
    exact hkey
  exact this.trans htheta
