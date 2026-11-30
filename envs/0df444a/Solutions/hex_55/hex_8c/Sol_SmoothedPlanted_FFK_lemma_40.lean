-- Prove2me | solution 1 for SmoothedPlanted.FFK.lemma_40
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-30T03:02:12.720131+00:00
-- url     : https://prove2.me/submissions/2d03abb2-cdd9-4104-a8b3-88a5aba7fcd0

import Definitions.hex_2d.hex_78.Def_SmoothedPlanted_FFK_Theta
import Definitions.hex_a6.hex_8c.Def_SmoothedPlanted_FFK_Incompatibility
import Definitions.hex_1c.hex_63.Def_SmoothedPlanted_FFK_Consistent

open scoped BigOperators
noncomputable section
open SmoothedPlanted.FFK



lemma allows_symm {V : Type} [LinearOrder V] {q : ℕ} (Y : CSP V q) (i j : V) (a b : Fin q) :
    allows Y i j a b = allows Y j i b a := by
  unfold allows
  rcases lt_trichotomy i j with h | rfl | h
  · rw [dif_pos h, dif_neg (not_lt.mpr h.le), dif_pos h]
  · simp
  · rw [dif_neg (not_lt.mpr h.le), dif_pos h, dif_pos h]

lemma allows_restrict {n q : ℕ} (Y : CSP (Fin n) q) (S : Finset (Fin n)) (s t : S) (h : s < t)
    (a b : Fin q) : allows (restrictCSP Y S) s t a b = allows Y s.val t.val a b := by
  unfold allows
  rw [dif_pos h, dif_pos (show s.val < t.val from h)]
  rfl

theorem c33_iff {n q : ℕ} (Y : CSP (Fin n) q) (S : Finset (Fin n))
    (σ : S → Fin q) (Δ : ℝ) :
    Consistent Y S σ Δ ↔
      (spannedEdges (incompatibility Y) (literalSet S σ) : ℝ) ≤ Δ := by
  classical
  unfold Consistent
  suffices hc : (violations Y S σ).card = spannedEdges (incompatibility Y) (literalSet S σ) by
    rw [hc]
  unfold violations spannedEdges literalSet
  have hadj : ∀ s t : S, s < t → ((incompatibility Y).Adj (s.val, σ s) (t.val, σ t) ↔
      allows (restrictCSP Y S) s t (σ s) (σ t) = false) := by
    intro s t hst
    have hne : s.val ≠ t.val := ne_of_lt (show s.val < t.val from hst)
    unfold incompatibility
    rw [SimpleGraph.fromRel_adj, allows_restrict Y S s t hst]
    constructor
    · rintro ⟨_, h | h⟩
      · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1 hne
        · exact h2
      · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1.symm hne
        · rw [allows_symm]; exact h2
    · intro h
      refine ⟨fun h' => hne (congrArg Prod.fst h'), Or.inl (Or.inr ⟨hne, h⟩)⟩
  refine Finset.card_bij (fun e _ => s((e.val.1.val, σ e.val.1), (e.val.2.val, σ e.val.2))) ?_ ?_ ?_
  · intro e he
    have he' := (Finset.mem_filter.mp he).2
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      Finset.mk_mem_sym2_iff]
    refine ⟨(hadj _ _ e.property).mpr he', ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨e.val.1, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨e.val.2, Finset.mem_univ _, rfl⟩
  · intro e _ e' _ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have a1 : e.val.1 = e'.val.1 := Subtype.ext (congrArg Prod.fst h1)
      have a2 : e.val.2 = e'.val.2 := Subtype.ext (congrArg Prod.fst h2)
      exact Subtype.ext (Prod.ext a1 a2)
    · have a1 : e.val.1 = e'.val.2 := Subtype.ext (congrArg Prod.fst h1)
      have a2 : e.val.2 = e'.val.1 := Subtype.ext (congrArg Prod.fst h2)
      have := e.property; have := e'.property
      exfalso
      have : e.val.1 < e.val.1 := by
        calc e.val.1 < e.val.2 := e.property
          _ = e'.val.1 := a2
          _ < e'.val.2 := e'.property
          _ = e.val.1 := a1.symm
      exact lt_irrefl _ this
  · intro z hz
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hz
    obtain ⟨hzE, hzL⟩ := hz
    induction z using Sym2.ind with
    | h a b =>
      rw [Finset.mk_mem_sym2_iff] at hzL
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hzL.1
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hzL.2
      rw [SimpleGraph.mem_edgeSet] at hzE
      rcases lt_trichotomy s t with hst | rfl | hst
      · refine ⟨⟨(s, t), hst⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hadj s t hst).mp hzE⟩
      · exact absurd hzE (SimpleGraph.irrefl _)
      · refine ⟨⟨(t, s), hst⟩, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hadj t s hst).mp hzE.symm⟩
        · exact Sym2.eq_swap

lemma sum_split_diag {V : Type} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (v : V) :
    ∑ w, M v w = (∑ w, if v ≠ w then M v w else 0) + M v v := by
  have h : ∀ w, M v w = (if v ≠ w then M v w else 0) + (if v = w then M v w else 0) := by
    intro w; by_cases h : v = w <;> simp [h]
  conv_lhs => rw [Finset.sum_congr rfl (fun w _ => h w)]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq]; simp

lemma mass_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (Δ : ℝ)
    (hk : 1 ≤ k) (M : Gram V) (hM : thetaFeasible G k Δ M) : mass M ≤ k := by
  classical
  obtain ⟨hP, h1, hdiag, hnn, hoff, -⟩ := hM
  set s := mass M with hs
  have s0 : 0 ≤ s := Finset.sum_nonneg (fun v _ => hnn v v)
  let u : Option V → ℝ := fun o => match o with | none => -s | some _ => 1
  have hq := hP.dotProduct_mulVec_nonneg u
  have hsym : ∀ v, M (some v) none = M none (some v) := by
    intro v; have := hP.1.apply none (some v); simpa using this
  have hexp : star u ⬝ᵥ (Matrix.mulVec M u) = s^2 - 2*s*s + (s + ∑ v, ∑ w, if v ≠ w then M (some v) (some w) else 0) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_option, star_trivial, u]
    have e1 : ∑ v, M none (some v) = s := by rw [hs, mass]; exact Finset.sum_congr rfl (fun v _ => hdiag v)
    have e2 : ∑ v : V, (M (some v) none * -s + ∑ w, M (some v) (some w) * 1) =
        -s*s + (s + ∑ v, ∑ w, if v ≠ w then M (some v) (some w) else 0) := by
      rw [Finset.sum_add_distrib]
      simp only [hsym, mul_one]
      rw [← Finset.sum_mul, e1]
      have : ∑ v : V, ∑ w, M (some v) (some w) = ∑ v, ((∑ w, if v ≠ w then M (some v) (some w) else 0) + M (some v) (some v)) :=
        Finset.sum_congr rfl (fun v _ => sum_split_diag (fun a b => M (some a) (some b)) v)
      rw [this, Finset.sum_add_distrib, hs, mass]; ring
    simp only [mul_one, one_mul] at e2 ⊢
    rw [e2, h1]
    rw [e1]; ring
  rw [hexp] at hq
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

lemma card_lit {n q : ℕ} (S : Finset (Fin n)) (σ : S → Fin q) : (literalSet S σ).card = S.card := by
  classical
  unfold literalSet
  rw [Finset.card_image_of_injective _ (fun s t h => Subtype.ext (congrArg Prod.fst h))]
  simp

lemma mem_lit {n q : ℕ} (S : Finset (Fin n)) (σ : S → Fin q) (x : Fin n × Fin q) :
    x ∈ literalSet S σ ↔ ∃ s : S, (s.val, σ s) = x := by
  classical
  unfold literalSet; simp


lemma allows_restrict' {n q : ℕ} (Y : CSP (Fin n) q) (T : Finset (Fin n)) (s t : T)
    (a b : Fin q) : allows (restrictCSP Y T) s t a b = allows Y s.val t.val a b := by
  unfold allows
  by_cases h : s < t
  · rw [dif_pos h, dif_pos (show s.val < t.val from h)]; rfl
  · rw [dif_neg h, dif_neg (show ¬ s.val < t.val from h)]
    by_cases h' : t < s
    · rw [dif_pos h', dif_pos (show t.val < s.val from h')]; rfl
    · rw [dif_neg h', dif_neg (show ¬ t.val < s.val from h')]

lemma inj_sum_le {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (e : α → β)
    (he : Function.Injective e) (F : β → β → ℝ) (hF : ∀ x y, 0 ≤ F x y) :
    ∑ a, ∑ b, F (e a) (e b) ≤ ∑ x, ∑ y, F x y := by
  have h1 : ∀ a, ∑ b, F (e a) (e b) = ∑ y ∈ Finset.univ.image e, F (e a) y := by
    intro a; rw [Finset.sum_image (fun x _ y _ h => he h)]
  simp only [h1]
  rw [← Finset.sum_image (f := fun x => ∑ y ∈ Finset.univ.image e, F x y) (fun x _ y _ h => he h)]
  calc ∑ x ∈ Finset.univ.image e, ∑ y ∈ Finset.univ.image e, F x y
      ≤ ∑ x ∈ Finset.univ.image e, ∑ y, F x y :=
        Finset.sum_le_sum (fun x _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun y _ _ => hF x y))
    _ ≤ ∑ x, ∑ y, F x y := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun x _ _ => Finset.sum_nonneg (fun y _ => hF x y))

theorem solution {n q : ℕ} (Y : CSP (Fin n) q) (S : Finset (Fin n))
    (σ : S → Fin q) (k : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ) (hk : 1 ≤ k)
    (hS : S.card = k) (hσ : Consistent Y S σ Δ)
    (M : Gram (Fin n × Fin q)) (hM : liftedOptimal (incompatibility Y) k Δ M) :
    (∑ i ∈ Sᶜ, variableMass M i) = (∑ i ∈ Sᶜ, ∑ a : Fin q, M (some (i,a)) (some (i,a))) ∧
    (∑ i ∈ Sᶜ, variableMass M i) ≤ theta (incompatibility (restrictCSP Y Sᶜ)) k Δ := by
  classical
  refine ⟨rfl, ?_⟩
  obtain ⟨⟨hP, h1, hdiag, hnn, hoff, hedge⟩, hvm⟩ := hM.1
  let e : (↥Sᶜ × Fin q) → Fin n × Fin q := fun x => (x.1.val, x.2)
  have he : Function.Injective e := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [e, Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) h.2
  let f : Option (↥Sᶜ × Fin q) → Option (Fin n × Fin q) := Option.map e
  let N : Gram (↥Sᶜ × Fin q) := M.submatrix f f
  have hNe : ∀ v w, N (some v) (some w) = M (some (e v)) (some (e w)) := fun v w => rfl
  set G := incompatibility Y
  set G' := incompatibility (restrictCSP Y Sᶜ)
  have hadj : ∀ v w, G'.Adj v w ↔ G.Adj (e v) (e w) := by
    intro v w
    simp only [G, G', incompatibility, SimpleGraph.fromRel_adj, allows_restrict', e, ne_eq,
      Prod.mk.injEq, Subtype.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun h => h1 (Prod.ext (Subtype.ext h.1) h.2), h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun h => h1 ⟨congrArg (fun x : (↥Sᶜ × Fin q) => x.1.val) h, congrArg Prod.snd h⟩, h2⟩
  have hfeas : liftedFeasible G' k Δ N := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact hP.submatrix f
    · simpa [N, f] using h1
    · intro v; rw [hNe]; simpa [N, f] using hdiag (e v)
    · intro v w; rw [hNe]; exact hnn _ _
    · refine le_trans ?_ hoff
      have := inj_sum_le e he (fun x y => if x ≠ y then M (some x) (some y) else 0)
        (fun x y => by split_ifs <;> simp [hnn])
      refine le_trans (le_of_eq ?_) this
      refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => ?_))
      rw [hNe]; simp only [he.ne_iff]
    · refine le_trans ?_ hedge
      have := inj_sum_le e he (fun x y => if G.Adj x y then M (some x) (some y) else 0)
        (fun x y => by split_ifs <;> simp [hnn])
      refine div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) this) (by norm_num)
      refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => ?_))
      rw [hNe]; simp only [hadj]
    · intro i
      have := hvm i.val
      unfold variableMass at this ⊢
      simpa [hNe, e] using this
  have hmass : mass N = ∑ i ∈ Sᶜ, variableMass M i := by
    unfold mass variableMass
    rw [Fintype.sum_prod_type]
    simp only [hNe, e]
    exact Finset.sum_coe_sort Sᶜ (fun i => ∑ a, M (some (i, a)) (some (i, a)))
  rw [← hmass]
  apply le_csSup
  · refine ⟨k, ?_⟩
    rintro z ⟨N', hN', rfl⟩
    exact mass_le G' k Δ hk N' hN'.1
  · exact ⟨N, hfeas, rfl⟩
