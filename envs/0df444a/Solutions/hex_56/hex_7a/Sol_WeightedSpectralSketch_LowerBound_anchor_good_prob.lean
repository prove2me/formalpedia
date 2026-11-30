-- Prove2me | solution 1 for WeightedSpectralSketch.LowerBound.anchor_good_prob
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:36:16.546884+00:00
-- url     : https://prove2.me/submissions/ba063f22-a08e-4e62-a2d0-43839838a643

import Mathlib
import Definitions.hex_fd.hex_be.Def_WeightedSpectralSketch_LowerBound_Graph
import Definitions.hex_b8.hex_7a.Def_WeightedSpectralSketch_LowerBound_Stat
import Definitions.hex_d0.hex_58.Def_WeightedSpectralSketch_LowerBound_Leverage
import Definitions.hex_cf.hex_84.Def_WeightedSpectralSketch_LowerBound_Anchor
import Definitions.hex_63.hex_6a.Def_WeightedSpectralSketch_LowerBound_Reserve
import Theorems.hex_91.hex_57.Thm_WeightedSpectralSketch_LowerBound_leave_one_out_leverage

namespace WeightedSpectralSketch.LowerBound.SYMAux

open Classical

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Permutations of `X` supported in `S`. -/
noncomputable def permH (S : Finset X) : Finset (Equiv.Perm X) :=
  Finset.univ.filter (fun τ => ∀ x, x ∉ S → τ x = x)

lemma mem_permH {S : Finset X} {τ : Equiv.Perm X} : τ ∈ permH S ↔ ∀ x, x ∉ S → τ x = x := by
  simp [permH]

lemma one_mem_permH (S : Finset X) : (1 : Equiv.Perm X) ∈ permH S := by
  rw [mem_permH]; intro x _; rfl

lemma mul_mem_permH {S : Finset X} {τ μ : Equiv.Perm X} (h1 : τ ∈ permH S) (h2 : μ ∈ permH S) :
    τ * μ ∈ permH S := by
  rw [mem_permH] at *; intro x hx
  simp [Equiv.Perm.mul_apply, h2 x hx, h1 x hx]

lemma inv_mem_permH {S : Finset X} {τ : Equiv.Perm X} (h1 : τ ∈ permH S) : τ⁻¹ ∈ permH S := by
  rw [mem_permH] at *; intro x hx
  have := h1 x hx
  rw [Equiv.Perm.inv_eq_iff_eq]; exact this.symm

lemma swap_mem_permH {S : Finset X} {a b : X} (ha : a ∈ S) (hb : b ∈ S) :
    Equiv.swap a b ∈ permH S := by
  rw [mem_permH]; intro x hx
  apply Equiv.swap_apply_of_ne_of_ne
  · rintro rfl; exact hx ha
  · rintro rfl; exact hx hb

lemma permH_mapsTo {S : Finset X} {τ : Equiv.Perm X} (h : τ ∈ permH S) {a : X} (ha : a ∈ S) :
    τ a ∈ S := by
  by_contra hc
  rw [mem_permH] at h
  have := h _ hc
  have : τ a = a := τ.injective this
  rw [this] at hc; exact hc ha

lemma sum_trans (τ : Equiv.Perm X) (F : (X ≃ Y) → ℝ) :
    ∑ σ : X ≃ Y, F (τ.trans σ) = ∑ σ, F σ := by
  let e : (X ≃ Y) ≃ (X ≃ Y) :=
    ⟨fun σ => τ.trans σ, fun σ => τ.symm.trans σ, fun σ => by ext; simp, fun σ => by ext; simp⟩
  exact Equiv.sum_comp e F

/-- Fibers of a position map have equal sizes, given a left translation. -/
lemma fiber_card_eq {S : Finset X} {P : Type*} [DecidableEq P] (φ : Equiv.Perm X → P)
    (k : Equiv.Perm X) (hk : k ∈ permH S) (p p' : P)
    (hφ : ∀ τ, φ τ = p → φ (k * τ) = p') (hφ' : ∀ τ, φ τ = p' → φ (k⁻¹ * τ) = p) :
    ((permH S).filter (fun τ => φ τ = p)).card = ((permH S).filter (fun τ => φ τ = p')).card := by
  apply Finset.card_bij' (fun τ _ => k * τ) (fun τ _ => k⁻¹ * τ)
  · intro τ hτ; simp only [Finset.mem_filter] at hτ ⊢
    exact ⟨mul_mem_permH hk hτ.1, hφ τ hτ.2⟩
  · intro τ hτ; simp only [Finset.mem_filter] at hτ ⊢
    exact ⟨mul_mem_permH (inv_mem_permH hk) hτ.1, hφ' τ hτ.2⟩
  · intro τ _; simp
  · intro τ _; simp

/-- General averaging. -/
lemma avg_core (S : Finset X) {P : Type*} [DecidableEq P] (T : Finset P)
    (φ : Equiv.Perm X → P) (hφ : ∀ τ ∈ permH S, φ τ ∈ T) (c : ℕ)
    (hc : ∀ p ∈ T, ((permH S).filter (fun τ => φ τ = p)).card = c)
    (V : (X ≃ Y) → ℝ) (G : (X ≃ Y) → P → ℝ)
    (hVG : ∀ τ ∈ permH S, ∀ σ, V (τ.trans σ) = G σ (φ τ)) :
    ∑ σ, V σ = ∑ σ, (∑ p ∈ T, G σ p) / T.card := by
  have hH : (permH S).card = c * T.card := by
    rw [Finset.card_eq_sum_card_fiberwise hφ, Finset.sum_congr rfl hc]; simp [mul_comm]
  have hHpos : 0 < (permH S).card := Finset.card_pos.2 ⟨1, one_mem_permH S⟩
  have hfib : ∀ σ, ∑ τ ∈ permH S, G σ (φ τ) = c * ∑ p ∈ T, G σ p := by
    intro σ
    rw [← Finset.sum_fiberwise_of_maps_to hφ, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p hp
    rw [Finset.sum_congr rfl (g := fun _ => G σ p)]
    · simp [hc p hp]
    · intro τ hτ; simp only [Finset.mem_filter] at hτ; rw [hτ.2]
  have key : ((permH S).card : ℝ) * ∑ σ, V σ = ∑ σ, (c : ℝ) * ∑ p ∈ T, G σ p := by
    calc ((permH S).card : ℝ) * ∑ σ, V σ = ∑ τ ∈ permH S, ∑ σ, V σ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ τ ∈ permH S, ∑ σ, G σ (φ τ) := by
          apply Finset.sum_congr rfl; intro τ hτ
          rw [← sum_trans τ]; exact Finset.sum_congr rfl (fun σ _ => hVG τ hτ σ)
      _ = ∑ σ, ∑ τ ∈ permH S, G σ (φ τ) := Finset.sum_comm
      _ = ∑ σ, (c : ℝ) * ∑ p ∈ T, G σ p := Finset.sum_congr rfl (fun σ _ => hfib σ)
  have hc0 : (c : ℝ) ≠ 0 := by
    have : 0 < c * T.card := hH ▸ hHpos
    exact_mod_cast (Nat.pos_of_mul_pos_right this).ne'
  have hT0 : (T.card : ℝ) ≠ 0 := by
    have : 0 < c * T.card := hH ▸ hHpos
    exact_mod_cast (Nat.pos_of_mul_pos_left this).ne'
  have key' : (T.card : ℝ) * ∑ σ, V σ = ∑ σ, ∑ p ∈ T, G σ p := by
    rw [hH, ← Finset.mul_sum] at key; push_cast at key
    apply mul_left_cancel₀ hc0; rw [← mul_assoc]; exact key
  rw [← Finset.sum_div, eq_div_iff hT0, mul_comm]; exact key'

lemma prob_eq_sum (E : (X ≃ Y) → Prop) :
    WeightedSpectralSketch.LowerBound.prob E =
      (∑ σ : X ≃ Y, if E σ then (1 : ℝ) else 0) / Fintype.card (X ≃ Y) := by
  unfold WeightedSpectralSketch.LowerBound.prob
  rw [Finset.sum_boole]

theorem slot_sym (S : Finset X) (s : X) (hs : s ∈ S) (Q : (X ≃ Y) → Y → Prop)
    (hQ : ∀ τ : Equiv.Perm X, (∀ x, x ∉ S → τ x = x) → ∀ σ : X ≃ Y, Q (τ.trans σ) = Q σ) :
    WeightedSpectralSketch.LowerBound.prob (fun σ : X ≃ Y => Q σ (σ s)) =
      WeightedSpectralSketch.LowerBound.avg (fun σ : X ≃ Y =>
        (((S.map σ.toEmbedding).filter (Q σ)).card : ℝ) / S.card) := by
  rw [prob_eq_sum]; unfold WeightedSpectralSketch.LowerBound.avg; congr 1
  have hc : ∀ p ∈ S, ((permH S).filter (fun τ => τ s = p)).card =
      ((permH S).filter (fun τ => τ s = s)).card := by
    intro a ha
    refine (fiber_card_eq (fun τ => τ s) (Equiv.swap s a) (swap_mem_permH hs ha) s a ?_ ?_).symm
    · intro τ h; simp [Equiv.Perm.mul_apply, h]
    · intro τ h; simp [Equiv.Perm.mul_apply, h, Equiv.swap_inv]
  rw [avg_core S S (fun τ => τ s) (fun τ hτ => permH_mapsTo hτ hs) _ hc
    (fun σ => if Q σ (σ s) then (1 : ℝ) else 0) (fun σ a => if Q σ (σ a) then (1 : ℝ) else 0)]
  · apply Finset.sum_congr rfl; intro σ _
    congr 1
    rw [Finset.filter_map, Finset.card_map, Finset.card_filter]; push_cast; rfl
  · intro τ hτ σ
    rw [hQ τ (mem_permH.1 hτ) σ]; rfl

theorem pair_sym (S : Finset X) (s₁ s₂ : X) (h₁ : s₁ ∈ S) (h₂ : s₂ ∈ S) (h₁₂ : s₁ ≠ s₂)
    (Q : (X ≃ Y) → Y → Y → Prop)
    (hQ : ∀ τ : Equiv.Perm X, (∀ x, x ∉ S → τ x = x) → ∀ σ : X ≃ Y, Q (τ.trans σ) = Q σ) :
    WeightedSpectralSketch.LowerBound.prob (fun σ : X ≃ Y => Q σ (σ s₁) (σ s₂)) =
      WeightedSpectralSketch.LowerBound.avg (fun σ : X ≃ Y =>
        (((S.map σ.toEmbedding).offDiag.filter (fun p => Q σ p.1 p.2)).card : ℝ) /
          (S.card * (S.card - 1) : ℕ)) := by
  rw [prob_eq_sum]; unfold WeightedSpectralSketch.LowerBound.avg; congr 1
  have hφ : ∀ τ ∈ permH S, (τ s₁, τ s₂) ∈ S.offDiag := by
    intro τ hτ
    simp only [Finset.mem_offDiag]
    exact ⟨permH_mapsTo hτ h₁, permH_mapsTo hτ h₂, fun h => h₁₂ (τ.injective h)⟩
  have hc : ∀ p ∈ S.offDiag, ((permH S).filter (fun τ => (τ s₁, τ s₂) = p)).card =
      ((permH S).filter (fun τ => (τ s₁, τ s₂) = (s₁, s₂))).card := by
    rintro ⟨a, b⟩ hp
    simp only [Finset.mem_offDiag] at hp
    obtain ⟨ha, hb, hab⟩ := hp
    set k1 := Equiv.swap s₁ a
    set k := Equiv.swap (k1 s₂) b * k1
    have hk1 : k1 s₁ = a := by simp [k1]
    have hne : k1 s₂ ≠ a := by rw [← hk1]; exact fun h => h₁₂ (k1.injective h).symm
    have hks₁ : k s₁ = a := by
      simp only [k, Equiv.Perm.mul_apply, hk1]
      exact Equiv.swap_apply_of_ne_of_ne hne.symm hab
    have hks₂ : k s₂ = b := by simp [k, Equiv.Perm.mul_apply]
    have hkH : k ∈ permH S :=
      mul_mem_permH (swap_mem_permH (permH_mapsTo (swap_mem_permH h₁ ha) h₂) hb)
        (swap_mem_permH h₁ ha)
    refine (fiber_card_eq (fun τ => (τ s₁, τ s₂)) k hkH (s₁, s₂) (a, b) ?_ ?_).symm
    · intro τ h; simp only [Prod.mk.injEq] at h ⊢
      simp [Equiv.Perm.mul_apply, h.1, h.2, hks₁, hks₂]
    · intro τ h; simp only [Prod.mk.injEq] at h ⊢
      simp only [Equiv.Perm.mul_apply, h.1, h.2]
      exact ⟨(Equiv.Perm.inv_eq_iff_eq).2 hks₁.symm, (Equiv.Perm.inv_eq_iff_eq).2 hks₂.symm⟩
  rw [avg_core S S.offDiag (fun τ => (τ s₁, τ s₂)) hφ _ hc
    (fun σ => if Q σ (σ s₁) (σ s₂) then (1 : ℝ) else 0)
    (fun σ p => if Q σ (σ p.1) (σ p.2) then (1 : ℝ) else 0)]
  · apply Finset.sum_congr rfl; intro σ _
    have hcard : (S.offDiag.card : ℝ) = ((S.card * (S.card - 1) : ℕ) : ℝ) := by
      rw [Finset.offDiag_card, Nat.mul_sub_one]
    rw [hcard]; congr 1
    have hc2 : ((S.map σ.toEmbedding).offDiag.filter (fun p => Q σ p.1 p.2)).card =
        (S.offDiag.filter (fun p => Q σ (σ p.1) (σ p.2))).card := by
      apply Finset.card_nbij' (fun p => (σ.symm p.1, σ.symm p.2)) (fun p => (σ p.1, σ p.2))
      · intro p hp
        simp only [Finset.coe_filter, Finset.mem_offDiag, Finset.mem_map_equiv,
          Set.mem_setOf_eq] at hp ⊢
        simp only [Equiv.apply_symm_apply]
        exact ⟨⟨hp.1.1, hp.1.2.1, fun h => hp.1.2.2 (σ.symm.injective h)⟩, hp.2⟩
      · intro p hp
        simp only [Finset.coe_filter, Finset.mem_offDiag, Finset.mem_map_equiv,
          Set.mem_setOf_eq] at hp ⊢
        simp only [Equiv.symm_apply_apply]
        exact ⟨⟨hp.1.1, hp.1.2.1, fun h => hp.1.2.2 (σ.injective h)⟩, hp.2⟩
      · intro p _; simp
      · intro p _; simp
    rw [hc2, Finset.card_filter]; push_cast; rfl
  · intro τ hτ σ
    rw [hQ τ (mem_permH.1 hτ) σ]; rfl


lemma perm_symm_mem_iff {S : Finset X} {τ : Equiv.Perm X} (h : ∀ x, x ∉ S → τ x = x) (z : X) :
    τ.symm z ∈ S ↔ z ∈ S := by
  constructor
  · intro hz; by_contra hc
    have := h z hc
    have : τ.symm z = z := by rw [Equiv.symm_apply_eq]; exact this.symm
    rw [this] at hz; exact hc hz
  · intro hz; by_contra hc
    have := h _ hc
    simp at this
    rw [← this] at hc; exact hc hz

lemma map_trans_eq {S : Finset X} {τ : Equiv.Perm X} (h : ∀ x, x ∉ S → τ x = x) (π : X ≃ Y) :
    S.map (τ.trans π).toEmbedding = S.map π.toEmbedding := by
  ext y
  rw [Finset.mem_map_equiv, Finset.mem_map_equiv]
  simp only [Equiv.symm_trans_apply]
  exact perm_symm_mem_iff h _

section Lev
open WeightedSpectralSketch.LowerBound

lemma sum_extend {ι ι' : Type*} [Fintype ι] [Fintype ι'] {M : Type*} [AddCommMonoid M]
    (g : ι → ι') (hg : Function.Injective g) (c : ι → ℝ) (G : ι' → ℝ → M)
    (hG : ∀ j, G j 0 = 0) :
    ∑ j, G j (Function.extend g c 0 j) = ∑ i, G (g i) (c i) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨g, hg⟩))]
  · rw [Finset.sum_map]; apply Finset.sum_congr rfl; intro i _
    simp [hg.extend_apply]
  · intro j _ hj
    have : ¬ ∃ a, g a = j := by
      rintro ⟨a, rfl⟩; exact hj (Finset.mem_map_of_mem _ (Finset.mem_univ a))
    rw [Function.extend_apply' _ _ _ this]; simp [hG]

lemma lev_le_comp {ι ι' m : Type*} [Fintype ι] [Fintype ι'] (U : ι → m → ℝ) (U' : ι' → m → ℝ)
    (g : ι → ι') (hg : Function.Injective g) (hU : ∀ i, U' (g i) = U i) (v : m → ℝ) :
    lev U' v ≤ lev U v := by
  unfold lev
  refine le_iInf₂ fun c hc => ?_
  have h1 : ∑ j, Function.extend g c 0 j • U' j = v := by
    rw [sum_extend g hg c (fun j a => a • U' j) (fun j => zero_smul _ _)]
    simpa [hU] using hc
  refine (iInf₂_le (Function.extend g c 0) h1).trans (le_of_eq ?_)
  rw [sum_extend g hg c (fun j a => a ^ 2) (fun j => by simp)]

lemma rank_le_of_support {ι : Type*} [Fintype ι] {N : ℕ} (U : ι → Fin N → ℝ)
    (I : Finset (Fin N)) (h : ∀ i r, r ∉ I → U i r = 0) : (colMat U).rank ≤ I.card := by
  rw [Matrix.rank_eq_finrank_span_cols]
  have hle : Submodule.span ℝ (Set.range (colMat U).col) ≤
      Submodule.span ℝ ((I.image (fun r => (Pi.single r (1 : ℝ) : Fin N → ℝ)) : Finset _) : Set (Fin N → ℝ)) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have : (colMat U).col i = ∑ r ∈ I, U i r • (Pi.single r (1 : ℝ) : Fin N → ℝ) := by
      ext r'
      simp only [Matrix.col, colMat, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_apply,
        Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      split_ifs with hr
      · rfl
      · exact h i r' hr
    rw [this]
    refine Submodule.sum_mem _ (fun r hr => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    simp only [Finset.coe_image]; exact ⟨r, hr, rfl⟩
  refine (Submodule.finrank_mono hle).trans ((finrank_span_finset_le_card _).trans ?_)
  exact Finset.card_image_le

lemma clique_bad {N : ℕ} (D : Finset Y)
    (col : EdgeSlot Y → Fin N → ℝ) (Pbad : Y → Y → Prop)
    (hP : ∀ u v, u ∈ D → v ∈ D → (huv : u ≠ v) → Pbad u v →
      1 < lev (fun f : {f : EdgeSlot Y // (∀ w ∈ f.1, w ∈ D) ∧ f.1 ≠ s(u, v)} => col f.1)
        (col ⟨s(u, v), by simpa using huv⟩)) :
    ∃ (M : ℕ) (U : Fin M → Fin N → ℝ),
      (∀ k, ∃ f : EdgeSlot Y, (∀ w ∈ f.1, w ∈ D) ∧ U k = col f) ∧
      ((D.offDiag.filter (fun p => Pbad p.1 p.2)).card : ℝ) ≤ 4 * (colMat U).rank := by
  let E := {f : EdgeSlot Y // ∀ w ∈ f.1, w ∈ D}
  let eqv : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  let U : Fin (Fintype.card E) → Fin N → ℝ := fun k => col (eqv k).1
  refine ⟨_, U, fun k => ⟨(eqv k).1, (eqv k).2, rfl⟩, ?_⟩
  set badK := Finset.univ.filter fun k : Fin (Fintype.card E) =>
    1 < lev (fun j : {j : Fin (Fintype.card E) // j ≠ k} => U j.1) (U k) with hbadK
  have hK : (badK.card : ℝ) ≤ 2 * (colMat U).rank := by
    have h31 := leave_one_out_leverage U
    rcases Nat.eq_zero_or_pos (Fintype.card E) with h0 | hpos
    · have : badK = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro k; exact absurd k.2 (by omega)
      rw [this]; simp
    · have hp : (0 : ℝ) < Fintype.card E := by exact_mod_cast hpos
      exact (div_le_div_iff_of_pos_right hp).1 h31
  set F := D.offDiag.filter (fun p => Pbad p.1 p.2)
  set Bedges : Finset (Sym2 Y) := badK.image (fun k => (eqv k).1.1)
  have hsub : F.image (fun p => s(p.1, p.2)) ⊆ Bedges := by
    intro a ha
    simp only [Finset.mem_image, F, Finset.mem_filter, Finset.mem_offDiag] at ha
    obtain ⟨⟨u, v⟩, ⟨⟨hu, hv, huv⟩, hb⟩, rfl⟩ := ha
    have hnd : ¬ (s(u, v)).IsDiag := by simpa using huv
    let e : E := ⟨⟨s(u, v), hnd⟩, by
      intro w hw; rcases Sym2.mem_iff.1 hw with rfl | rfl <;> assumption⟩
    have hlev := hP u v hu hv huv hb
    simp only [Finset.mem_image, Bedges]
    refine ⟨eqv.symm e, ?_, by simp [e]⟩
    simp only [badK, Finset.mem_filter, Finset.mem_univ, true_and]
    have hUk : U (eqv.symm e) = col ⟨s(u, v), hnd⟩ := by simp [U, e]
    rw [hUk]
    refine lt_of_lt_of_le hlev ?_
    have hne : ∀ j : {j : Fin (Fintype.card E) // j ≠ eqv.symm e}, (eqv j.1).1.1 ≠ s(u, v) := by
      intro j hc
      apply j.2
      have : eqv j.1 = e := Subtype.ext (Subtype.ext hc)
      rw [Equiv.eq_symm_apply]; exact this
    refine lev_le_comp _ _ (fun j => ⟨(eqv j.1).1, (eqv j.1).2, hne j⟩) ?_ ?_ _
    · intro j j' hjj
      simp only [Subtype.mk.injEq] at hjj
      exact Subtype.ext (eqv.injective (Subtype.ext hjj))
    · intro j; rfl
  have hcard : F.card ≤ 2 * (F.image (fun p => s(p.1, p.2))).card := by
    apply Finset.card_le_mul_card_image
    intro a ha
    simp only [Finset.mem_image] at ha
    obtain ⟨⟨u, v⟩, _, rfl⟩ := ha
    calc (F.filter (fun p => s(p.1, p.2) = s(u, v))).card ≤ ({(u, v), (v, u)} : Finset (Y × Y)).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter] at hp
          rcases Sym2.eq_iff.1 hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [Prod.ext_iff, h1, h2]
          · simp [Prod.ext_iff, h1, h2]
      _ ≤ 2 := by
          refine (Finset.card_insert_le _ _).trans ?_; simp
  have h1 : (F.card : ℝ) ≤ 2 * Bedges.card := by
    have := (Finset.card_le_card hsub)
    have h2 : (F.card : ℝ) ≤ 2 * ((F.image (fun p => s(p.1, p.2))).card : ℝ) := by exact_mod_cast hcard
    have h3 : ((F.image (fun p => s(p.1, p.2))).card : ℝ) ≤ Bedges.card := by exact_mod_cast this
    linarith
  have h4 : (Bedges.card : ℝ) ≤ badK.card := by exact_mod_cast Finset.card_image_le
  linarith

end Lev

section Anchor
open WeightedSpectralSketch.LowerBound Matrix

lemma avg_le_const {Z : Type*} [Fintype Z] (f : Z → ℝ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ z, f z ≤ c) :
    avg f ≤ c := by
  unfold avg
  rcases Nat.eq_zero_or_pos (Fintype.card Z) with h0 | hpos
  · rw [h0]; simp [hc]
  · have hp : (0 : ℝ) < Fintype.card Z := by exact_mod_cast hpos
    rw [div_le_iff₀ hp]
    calc ∑ z, f z ≤ ∑ _z : Z, c := Finset.sum_le_sum (fun z _ => h z)
      _ = c * Fintype.card Z := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

lemma halfBlock_ne_zero {ℓ : ℕ} [NeZero ℓ] (hℓ : 2 ≤ ℓ) : halfBlock ℓ ≠ 0 := by
  intro h
  have h1 : (halfBlock ℓ : ℕ) = ℓ / 2 := by
    simp only [halfBlock, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (Nat.div_lt_self (by omega) (by norm_num))
  have h2 := congrArg Fin.val h
  rw [h1] at h2; simp at h2; omega

lemma anchor_hP {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (A : Matrix (Fin N) (EdgeSlot V) ℝ) (D : Finset V) (u v : V) (hu : u ∈ D) (hv : v ∈ D)
    (huv : u ≠ v) (hbad : ¬ AnchorGood A (D \ {u, v}) s(u, v)) :
    1 < lev (fun f : {f : EdgeSlot V // (∀ w ∈ f.1, w ∈ D) ∧ f.1 ≠ s(u, v)} => Aᵀ f.1)
      (Aᵀ ⟨s(u, v), by simpa using huv⟩) := by
  set C := D \ {u, v} with hCdef
  have hC : ∀ w, w ∈ C ↔ w ∈ D ∧ w ≠ u ∧ w ≠ v := by intro w; simp [C]
  unfold AnchorGood at hbad
  rw [not_le] at hbad
  have hcol : colS A s(u, v) = Aᵀ ⟨s(u, v), by simpa using huv⟩ := by
    simp [colS, huv]
  rw [hcol] at hbad
  refine lt_of_lt_of_le hbad ?_
  have nd : ∀ p : {p : V × C // p.1 ∈ s(u, v)}, ¬ (s(p.1.1, p.1.2.1)).IsDiag := by
    intro p
    have h1 := (hC p.1.2.1).1 p.1.2.2
    have h2 := Sym2.mem_iff.1 p.2
    simp only [Sym2.mk_isDiag_iff]
    rintro heq; rw [← heq] at h1; rcases h2 with h2 | h2 <;> simp_all
  have sub : ∀ p : {p : V × C // p.1 ∈ s(u, v)}, ∀ w ∈ s(p.1.1, p.1.2.1), w ∈ D := by
    intro p w hw
    rcases Sym2.mem_iff.1 hw with rfl | rfl
    · rcases Sym2.mem_iff.1 p.2 with h | h <;> rw [h] <;> assumption
    · exact ((hC _).1 p.1.2.2).1
  have ne : ∀ p : {p : V × C // p.1 ∈ s(u, v)}, s(p.1.1, p.1.2.1) ≠ s(u, v) := by
    intro p heq
    have hm : p.1.2.1 ∈ s(u, v) := by
      have h := Sym2.mem_mk_right p.1.1 p.1.2.1
      rwa [heq] at h
    have h1 := (hC p.1.2.1).1 p.1.2.2
    rcases Sym2.mem_iff.1 hm with h | h <;> simp_all
  have subk : ∀ k : anchorEdges C, ∀ w ∈ k.1.1, w ∈ D := fun k w hw => ((hC w).1 (k.2 w hw)).1
  have nek : ∀ k : anchorEdges C, k.1.1 ≠ s(u, v) := by
    intro k heq
    have hm : u ∈ k.1.1 := by
      have h := Sym2.mem_mk_left u v
      rwa [← heq] at h
    have := (hC u).1 (k.2 u hm)
    exact this.2.1 rfl
  let h : ({p : V × C // p.1 ∈ s(u, v)} ⊕ anchorEdges C) →
      {f : EdgeSlot V // (∀ w ∈ f.1, w ∈ D) ∧ f.1 ≠ s(u, v)} :=
    Sum.elim (fun p => ⟨⟨s(p.1.1, p.1.2.1), nd p⟩, sub p, ne p⟩) (fun k => ⟨k.1, subk k, nek k⟩)
  have hh : ∀ i, Aᵀ (h i).1 = endpointCols A C s(u, v) i := by
    rintro (p | k)
    · simp only [h, Sum.elim_inl, endpointCols, colS]; rw [dif_neg (nd p)]
    · rfl
  have hsurj : Function.Surjective h := by
    rintro ⟨⟨e, he⟩, hD, hne⟩
    induction e using Sym2.inductionOn with
    | hf a b =>
      have hab : a ≠ b := by simpa using he
      have ha : a ∈ D := hD a (Sym2.mem_mk_left _ _)
      have hb : b ∈ D := hD b (Sym2.mem_mk_right _ _)
      by_cases hac : a ∈ C
      · by_cases hbc : b ∈ C
        · refine ⟨Sum.inr ⟨⟨s(a, b), he⟩, ?_⟩, rfl⟩
          intro w hw; rcases Sym2.mem_iff.1 hw with rfl | rfl <;> assumption
        · have hb' : b = u ∨ b = v := by
            have := (hC b).not.1 hbc; tauto
          refine ⟨Sum.inl ⟨(b, ⟨a, hac⟩), Sym2.mem_iff.2 hb'⟩, ?_⟩
          exact Subtype.ext (Subtype.ext Sym2.eq_swap)
      · have ha' : a = u ∨ a = v := by
          have := (hC a).not.1 hac; tauto
        by_cases hbc : b ∈ C
        · exact ⟨Sum.inl ⟨(a, ⟨b, hbc⟩), Sym2.mem_iff.2 ha'⟩, rfl⟩
        · exfalso
          have hb' : b = u ∨ b = v := by
            have := (hC b).not.1 hbc; tauto
          apply hne
          rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
          · exact absurd rfl hab
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hab
  refine lev_le_comp _ _ (Function.surjInv hsurj) (Function.injective_surjInv hsurj) ?_ _
  intro f
  rw [← hh, Function.surjInv_eq hsurj f]

theorem anchor_good_main {ℓ b : ℕ} [NeZero ℓ] (hb : 2 ≤ b) (hℓ : 2 ≤ ℓ) (hℓe : Even ℓ)
    {V : Type*} [Fintype V] [DecidableEq V] (hV : Fintype.card V = 2 * (ℓ * b)) (jx jy : Fin b)
    {N : ℕ} (A : Matrix (Fin N) (EdgeSlot V) ℝ) :
    prob (fun π : AnchSlot ℓ b ≃ V => ¬ AnchorGood A (anchorSet π) (anchQuery π jx jy)) ≤
      2 * (N : ℝ) / ((ℓ * b + 2).choose 2 : ℕ) := by
  set s1 : AnchSlot ℓ b := Sum.inr (0, jx) with hs1
  set s2 : AnchSlot ℓ b := Sum.inr (halfBlock ℓ, jy) with hs2
  have h12 : s1 ≠ s2 := by
    intro h; simp only [s1, s2, Sum.inr.injEq, Prod.mk.injEq] at h
    exact halfBlock_ne_zero hℓ h.1.symm
  set S : Finset (AnchSlot ℓ b) := Finset.univ.map Function.Embedding.inl ∪ {s1, s2} with hSdef
  have hS : S.card = ℓ * b + 2 := by
    rw [Finset.card_union_of_disjoint]
    · rw [Finset.card_pair h12]; simp
    · rw [Finset.disjoint_left]; intro x hx hx2
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.inl_apply] at hx
      obtain ⟨i, rfl⟩ := hx
      simp [s1, s2] at hx2
  have hanch : ∀ π : AnchSlot ℓ b ≃ V, anchorSet π = (S.map π.toEmbedding) \ {π s1, π s2} := by
    intro π; ext v
    obtain ⟨z, rfl⟩ := π.surjective v
    simp only [anchorSet, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply,
      Finset.mem_sdiff, Finset.mem_map_equiv, Finset.mem_insert, Finset.mem_singleton,
      EmbeddingLike.apply_eq_iff_eq]
    rcases z with i | p
    · simp [S, s1, s2]
    · simp only [Sum.isLeft_inr, Bool.false_eq_true, false_iff, not_and, not_or]
      intro hz h1
      simp only [S, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.inl_apply, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with ⟨i, hi⟩ | hz | hz
      · exact absurd hi (by simp)
      · exact absurd hz h1
      · exact fun h => h hz
  have heq : (fun π : AnchSlot ℓ b ≃ V => ¬ AnchorGood A (anchorSet π) (anchQuery π jx jy)) =
      fun π => (fun (π : AnchSlot ℓ b ≃ V) (u v : V) =>
        ¬ AnchorGood A ((S.map π.toEmbedding) \ {u, v}) s(u, v)) π (π s1) (π s2) := by
    funext π; rw [hanch]; rfl
  have h1S : s1 ∈ S := by simp [S]
  have h2S : s2 ∈ S := by simp [S]
  rw [heq]
  refine le_trans (le_of_eq (pair_sym S s1 s2 h1S h2S h12
    (fun (π : AnchSlot ℓ b ≃ V) (u v : V) => ¬ AnchorGood A ((S.map π.toEmbedding) \ {u, v}) s(u, v))
    (by intro τ hτ π; funext u v; rw [map_trans_eq hτ]))) ?_
  have hm : ((S.card * (S.card - 1) : ℕ) : ℝ) = ((ℓ * b : ℕ) + 2) * ((ℓ * b : ℕ) + 1) := by
    rw [hS]; push_cast; ring
  have hch : (((ℓ * b + 2).choose 2 : ℕ) : ℝ) = ((ℓ * b : ℕ) + 2) * ((ℓ * b : ℕ) + 1) / 2 := by
    rw [Nat.cast_choose_two]; push_cast; ring
  have hpos : (0 : ℝ) < ((ℓ * b : ℕ) + 2) * ((ℓ * b : ℕ) + 1) := by positivity
  have hfin : 4 * (N : ℝ) / (((ℓ * b : ℕ) + 2) * ((ℓ * b : ℕ) + 1)) =
      2 * (N : ℝ) / (((ℓ * b + 2).choose 2 : ℕ) : ℝ) := by
    rw [hch]; field_simp; ring
  rw [← hfin]
  apply avg_le_const _ _ (by positivity)
  intro π
  rw [hm]
  apply div_le_div_of_nonneg_right _ hpos.le
  obtain ⟨M, U, -, hle⟩ := clique_bad (S.map π.toEmbedding) (fun e => Aᵀ e)
    (fun u v => ¬ AnchorGood A ((S.map π.toEmbedding) \ {u, v}) s(u, v))
    (fun u v hu hv huv hb => anchor_hP A _ u v hu hv huv hb)
  have hr : ((colMat U).rank : ℝ) ≤ N := by
    have := (colMat U).rank_le_card_height; simpa using (show ((colMat U).rank : ℝ) ≤ Fintype.card (Fin N) by exact_mod_cast this)
  linarith

end Anchor

end WeightedSpectralSketch.LowerBound.SYMAux

open WeightedSpectralSketch.LowerBound Matrix in
theorem solution {ℓ b : ℕ} [NeZero ℓ] (hb : 2 ≤ b) (hℓ : 2 ≤ ℓ) (hℓe : Even ℓ)
    {V : Type*} [Fintype V] [DecidableEq V] (hV : Fintype.card V = 2 * (ℓ * b)) (jx jy : Fin b)
    {N : ℕ} (A : Matrix (Fin N) (EdgeSlot V) ℝ) :
    prob (fun π : AnchSlot ℓ b ≃ V => ¬ AnchorGood A (anchorSet π) (anchQuery π jx jy)) ≤
      2 * (N : ℝ) / ((ℓ * b + 2).choose 2 : ℕ) :=
  WeightedSpectralSketch.LowerBound.SYMAux.anchor_good_main hb hℓ hℓe hV jx jy A
