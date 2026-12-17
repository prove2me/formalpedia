-- Prove2me | solution 1 for Moise.isPLMap_of_affine_on_subdivision_finite
-- status  : ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T23:24:23.472699+00:00
-- url     : https://prove2.me/submissions/51a9b5e5-820d-470d-b4bc-df92fe51d45c

import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex

open Moise
open scoped BigOperators

private abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Functional (n : ℕ) := Ambient n →ᵃ[ℝ] ℝ

private def StrictSignCond {n : ℕ} (s : Fin 3) (φ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  match s with
  | 0 => φ x = 0
  | 1 => 0 < φ x
  | 2 => φ x < 0

private def ClosedSignCond {n : ℕ} (s : Fin 3) (φ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  match s with
  | 0 => φ x = 0
  | 1 => 0 ≤ φ x
  | 2 => φ x ≤ 0

private def SignLe {α : Type*} (t s : α → Fin 3) : Prop :=
  ∀ a, t a = 0 ∨ t a = s a

private def OpenCell {n : ℕ} (K₁ : Set (EuclideanSpace ℝ (Fin n)))
    (Φ : Finset (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ))
    (s : Φ → Fin 3) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ K₁ | ∀ φ : Φ, StrictSignCond (s φ) φ.1 x}

private def ClosedCell {n : ℕ} (Φ : Finset (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ))
    (s : Φ → Fin 3) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ φ : Φ, ClosedSignCond (s φ) φ.1 x}

private def CellChain {n : ℕ} (K₁ : Set (EuclideanSpace ℝ (Fin n)))
    (Φ : Finset (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ))
    (Γ : Finset (Φ → Fin 3)) : Prop :=
  Γ.Nonempty ∧
  (∀ s ∈ Γ, (OpenCell K₁ Φ s).Nonempty) ∧
  (∀ t₁ ∈ Γ, ∀ t₂ ∈ Γ, SignLe t₁ t₂ ∨ SignLe t₂ t₁)

private lemma strict_zero_iff {n : ℕ} {a : Fin 3} {φ : Functional n} {x : Ambient n}
    (h : StrictSignCond a φ x) : φ x = 0 ↔ a = 0 := by
  fin_cases a <;> simp_all [StrictSignCond, ne_of_gt, ne_of_lt]

private lemma strict_to_closed {n : ℕ} {a : Fin 3} {φ : Functional n} {x : Ambient n}
    (h : StrictSignCond a φ x) : ClosedSignCond a φ x := by
  fin_cases a <;> simp_all [StrictSignCond, ClosedSignCond, le_of_lt]

private lemma closed_of_zero {n : ℕ} (a : Fin 3) {φ : Functional n} {x : Ambient n}
    (h : φ x = 0) : ClosedSignCond a φ x := by
  fin_cases a <;> simp [ClosedSignCond, h]

private lemma closed_of_strict {n : ℕ} {Φ : Finset (Functional n)} {s t : Φ → Fin 3}
    {x : Ambient n} (hst : SignLe t s) (hx : ∀ φ : Φ, StrictSignCond (t φ) φ.1 x) :
    x ∈ ClosedCell Φ s := by
  intro φ
  rcases hst φ with h | h
  · exact closed_of_zero _ ((strict_zero_iff (hx φ)).2 h)
  · exact strict_to_closed (h ▸ hx φ)

private lemma signLe_refl {α : Type*} (s : α → Fin 3) : SignLe s s :=
  fun _ => Or.inr rfl

private lemma signLe_trans {α : Type*} {r s t : α → Fin 3}
    (hrs : SignLe r s) (hst : SignLe s t) : SignLe r t := by
  intro a
  rcases hrs a with h | h
  · exact Or.inl h
  · exact h ▸ hst a

private noncomputable def pointSign {n : ℕ} (Φ : Finset (Functional n)) (x : Ambient n) :
    Φ → Fin 3 :=
  fun φ => if φ.1 x = 0 then 0 else if 0 < φ.1 x then 1 else 2

private lemma strict_pointSign {n : ℕ} (Φ : Finset (Functional n)) (x : Ambient n)
    (φ : Φ) : StrictSignCond (pointSign Φ x φ) φ.1 x := by
  unfold pointSign
  split_ifs with h₀ h₁
  · exact h₀
  · exact h₁
  · exact lt_of_le_of_ne (le_of_not_gt h₁) h₀

private lemma pointSign_eq {n : ℕ} {Φ : Finset (Functional n)} {x : Ambient n}
    {s : Φ → Fin 3} (hx : ∀ φ : Φ, StrictSignCond (s φ) φ.1 x) : pointSign Φ x = s := by
  funext φ
  have h := hx φ
  generalize hs : s φ = a at h ⊢
  fin_cases a <;> simp_all [pointSign, StrictSignCond, ne_of_gt, ne_of_lt, not_lt_of_gt]

private lemma pointSign_le {n : ℕ} {Φ : Finset (Functional n)} {x : Ambient n}
    {s : Φ → Fin 3} (hx : x ∈ ClosedCell Φ s) : SignLe (pointSign Φ x) s := by
  intro φ
  have h := hx φ
  unfold pointSign
  split_ifs with h₀ h₁
  · exact Or.inl rfl
  · right
    generalize hs : s φ = a at h ⊢
    fin_cases a <;> simp_all [ClosedSignCond, not_le_of_gt]
  · right
    generalize hs : s φ = a at h ⊢
    fin_cases a <;> simp_all [ClosedSignCond]
    exact h₀ (le_antisymm h₁ h)

private lemma closedCell_eq_iInter {n : ℕ} (Φ : Finset (Functional n)) (s : Φ → Fin 3) :
    ClosedCell Φ s = ⋂ φ : Φ, {x | ClosedSignCond (s φ) φ.1 x} := by
  ext x
  simp [ClosedCell]

private lemma closedCell_convex {n : ℕ} (Φ : Finset (Functional n)) (s : Φ → Fin 3) :
    Convex ℝ (ClosedCell Φ s) := by
  rw [closedCell_eq_iInter]
  apply convex_iInter
  intro φ
  generalize s φ = a
  fin_cases a
  · exact (convex_singleton (0 : ℝ)).affine_preimage φ.1
  · exact (convex_Ici (0 : ℝ)).affine_preimage φ.1
  · exact (convex_Iic (0 : ℝ)).affine_preimage φ.1

private lemma closedCell_isClosed {n : ℕ} (Φ : Finset (Functional n)) (s : Φ → Fin 3) :
    IsClosed (ClosedCell Φ s) := by
  rw [closedCell_eq_iInter]
  apply isClosed_iInter
  intro φ
  have hc := φ.1.continuous_of_finiteDimensional
  generalize s φ = a
  fin_cases a
  · exact isClosed_eq hc continuous_const
  · exact isClosed_le continuous_const hc
  · exact isClosed_le hc continuous_const

private lemma lineMap_strict {n : ℕ} {Φ : Finset (Functional n)} {s : Φ → Fin 3}
    {p q : Ambient n} (hp : ∀ φ : Φ, StrictSignCond (s φ) φ.1 p)
    (hq : q ∈ ClosedCell Φ s) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∀ φ : Φ, StrictSignCond (s φ) φ.1 (AffineMap.lineMap p q r) := by
  intro φ
  have h₁ := hp φ
  have h₂ := hq φ
  generalize s φ = a at h₁ h₂ ⊢
  have hpos : 0 < 1 - r := sub_pos.mpr hr'
  fin_cases a <;>
    simp only [StrictSignCond, ClosedSignCond] at h₁ h₂ ⊢ <;>
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
  · simp [h₁, h₂]
  · exact add_pos_of_pos_of_nonneg (mul_pos hpos h₁) (mul_nonneg hr h₂)
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hpos h₁)
      (mul_nonpos_of_nonneg_of_nonpos hr h₂)

private lemma rank_lt_of_signLe {α : Type*} [Fintype α] {t s : α → Fin 3}
    (h : SignLe t s) (hne : t ≠ s) :
    (Finset.univ.filter (fun a => t a ≠ 0)).card <
      (Finset.univ.filter (fun a => s a ≠ 0)).card := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro a ha
    have hn := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h a).resolve_left hn ▸ hn⟩
  · intro he
    apply hne
    funext a
    rcases h a with hz | heq
    · by_contra hn
      have ha : a ∈ Finset.univ.filter (fun a => s a ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz ▸ Ne.symm hn⟩
      rw [← he] at ha
      exact (Finset.mem_filter.mp ha).2 hz
    · exact heq

private lemma chain_max {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {Φ : Finset (Functional n)}
    {Γ : Finset (Φ → Fin 3)} (hΓ : CellChain K Φ Γ) :
    ∃ s ∈ Γ, ∀ t ∈ Γ, SignLe t s := by
  classical
  obtain ⟨s, hs, hmax⟩ := Γ.exists_max_image
    (fun s => (Finset.univ.filter (fun a => s a ≠ 0)).card) hΓ.1
  refine ⟨s, hs, fun t ht => ?_⟩
  rcases hΓ.2.2 t ht s hs with h | h
  · exact h
  · by_cases he : s = t
    · rw [he]
      exact signLe_refl _
    · exact (not_lt_of_ge (hmax t ht) (rank_lt_of_signLe h he)).elim

private lemma chain_subset {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {Φ : Finset (Functional n)}
    {Γ Δ : Finset (Φ → Fin 3)} (hΓ : CellChain K Φ Γ) (hΔ : Δ.Nonempty) (hsub : Δ ⊆ Γ) :
    CellChain K Φ Δ :=
  ⟨hΔ, fun s hs => hΓ.2.1 s (hsub hs), fun s hs t ht => hΓ.2.2 s (hsub hs) t (hsub ht)⟩

private lemma chain_hull_subset {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {Φ : Finset (Functional n)}
    {b : (Φ → Fin 3) → Ambient n} {Γ : Finset (Φ → Fin 3)} {s : Φ → Fin 3}
    (hb : ∀ t, (OpenCell K Φ t).Nonempty → b t ∈ OpenCell K Φ t)
    (hne : ∀ t ∈ Γ, (OpenCell K Φ t).Nonempty) (hle : ∀ t ∈ Γ, SignLe t s) :
    convexHull ℝ (Γ.image b : Set (Ambient n)) ⊆ ClosedCell Φ s := by
  apply convexHull_min (fun x hx => ?_) (closedCell_convex Φ s)
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  exact closed_of_strict (hle t ht) (hb t (hne t ht)).2

private lemma affine_weighted_sum {n : ℕ} {ι : Type*} (φ : Functional n)
    (S : Finset ι) (w : ι → ℝ) (p : ι → Ambient n) :
    ∑ i ∈ S, w i * φ (p i) =
      φ.linear (∑ i ∈ S, w i • p i) + (∑ i ∈ S, w i) * φ 0 := by
  have h (u : Ambient n) : φ u = φ.linear u + φ 0 := by
    exact congrFun φ.decomp u
  conv_lhs =>
    arg 2
    ext i
    rw [h, mul_add]
  simp only [Finset.sum_add_distrib, Finset.sum_mul, map_sum, map_smul, smul_eq_mul]

private lemma exists_defining_functionals {n : ℕ} (S : Finset (Simplex n)) :
    ∃ Φ : Finset (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ),
      ∀ σ ∈ S, ∃ (Φ_eq Φ_ge : Finset (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ)),
        Φ_eq ⊆ Φ ∧ Φ_ge ⊆ Φ ∧
        ∀ x : EuclideanSpace ℝ (Fin n),
          x ∈ σ.carrier ↔ (∀ φ ∈ Φ_eq, φ x = 0) ∧ (∀ φ ∈ Φ_ge, 0 ≤ φ x) := by
  classical
  have hσ (σ : Simplex n) : ∃ (Φ_eq Φ_ge : Finset (Functional n)),
      ∀ x, x ∈ σ.carrier ↔ (∀ φ ∈ Φ_eq, φ x = 0) ∧ (∀ φ ∈ Φ_ge, 0 ≤ φ x) := by
    obtain ⟨T, hT, hind, hspan⟩ := exists_subset_affineIndependent_affineSpan_eq_top σ.affineIndep
    let B : AffineBasis T ℝ (Ambient n) :=
      ⟨Subtype.val, hind, by rwa [Subtype.range_coe]⟩
    let : Finite T := B.finite
    let : Fintype T := Fintype.ofFinite T
    -- The coordinates indexed by the added basis points must vanish.
    let I : Finset T := Finset.univ.filter (fun i : T => (i : Ambient n) ∈ σ.vertices)
    let J : Finset T := Finset.univ \ I
    have hI : I.image B = σ.vertices := by
      ext x
      simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      change (∃ i : T, (i : Ambient n) ∈ σ.vertices ∧ (i : Ambient n) = x) ↔ _
      exact ⟨fun ⟨i, hi, he⟩ => he ▸ hi, fun hx => ⟨⟨x, hT hx⟩, hx, rfl⟩⟩
    refine ⟨J.image B.coord, I.image B.coord, fun x => ?_⟩
    simp only [Finset.forall_mem_image]
    constructor
    · intro hx
      have hrepr : x ∈ convexHull ℝ (I.image B : Set (Ambient n)) := hI.symm ▸ hx
      have hB : x ∈ convexHull ℝ (Set.range B) := by
        apply convexHull_mono _ hrepr
        intro y hy
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        exact Set.mem_range_self i
      rw [B.convexHull_eq_nonneg_coord] at hB
      obtain ⟨w, _, hw₁, hwx⟩ := Finset.mem_convexHull'.mp hrepr
      have hBij : Function.Injective B := B.ind.injective
      rw [Finset.sum_image (fun _ _ _ _ h => hBij h)] at hw₁ hwx
      have hcomb : I.affineCombination ℝ B (fun i => w (B i)) = x := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁]
        exact hwx
      refine ⟨fun i hi => ?_, fun i _ => hB i⟩
      rw [← hcomb]
      exact B.coord_apply_combination_of_notMem (Finset.mem_sdiff.mp hi).2 hw₁
    · rintro ⟨heq, hge⟩
      have hsplit (f : T → ℝ) (hz : ∀ i ∈ J, f i = 0) :
          ∑ i ∈ I, f i = ∑ i, f i :=
        Finset.sum_subset (Finset.subset_univ _) (fun i hi hn => hz i (Finset.mem_sdiff.mpr ⟨hi, hn⟩))
      have hw : ∑ i ∈ I, B.coord i x = 1 :=
        (hsplit _ heq).trans (B.sum_coord_apply_eq_one x)
      rw [Simplex.carrier, ← hI]
      have hcomb := I.centerMass_mem_convexHull (w := fun i => B.coord i x) (z := B)
        (fun i hi => hge hi) (hw.symm ▸ zero_lt_one)
        (fun i hi => Finset.mem_coe.mpr (Finset.mem_image_of_mem B hi))
      have hsum : ∑ i ∈ I, B.coord i x • B i = ∑ i, B.coord i x • B i :=
        Finset.sum_subset (Finset.subset_univ _) (fun i hi hn => by
          rw [heq (Finset.mem_sdiff.mpr ⟨hi, hn⟩), zero_smul])
      rwa [Finset.centerMass_eq_of_sum_1 _ _ hw, hsum, B.linear_combination_coord_eq_self] at hcomb
  choose eqs ges hcuts using hσ
  let Φ := S.biUnion (fun σ => eqs σ ∪ ges σ)
  exact ⟨Φ, fun σ hσ => ⟨eqs σ, ges σ,
    fun φ hφ => Finset.mem_biUnion.mpr ⟨σ, hσ, Finset.mem_union_left _ hφ⟩,
    fun φ hφ => Finset.mem_biUnion.mpr ⟨σ, hσ, Finset.mem_union_right _ hφ⟩, hcuts σ⟩⟩

private lemma exists_separating_functional {α : Type*} {t s : α → Fin 3}
    (hle : SignLe t s) (hne : t ≠ s) : ∃ a, t a = 0 ∧ s a ≠ 0 := by
  by_contra! h
  apply hne
  funext a
  exact (hle a).elim (fun hz => hz.trans (h a hz).symm) id

private lemma cellChain_affineIndep {n : ℕ}
    (K₁ : Set (EuclideanSpace ℝ (Fin n))) (Φ : Finset (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ))
    (b : (Φ → Fin 3) → EuclideanSpace ℝ (Fin n))
    (hb : ∀ s, (OpenCell K₁ Φ s).Nonempty → b s ∈ OpenCell K₁ Φ s)
    {Γ : Finset (Φ → Fin 3)} (hΓ : CellChain K₁ Φ Γ) :
    AffineIndependent ℝ (fun v : Γ.image b => (v : EuclideanSpace ℝ (Fin n))) := by
  classical
  have hind : AffineIndependent ℝ (fun t : Γ => b t) := by
    rw [affineIndependent_iff]
    intro S w hw hsum i hi
    by_contra hn
    let T := S.filter (fun j => w j ≠ 0)
    have hT : T.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hn⟩⟩
    let rank (j : Γ) := (Finset.univ.filter (fun a => j.1 a ≠ 0)).card
    have le_of_rank (j l : Γ) (h : rank j ≤ rank l) : SignLe j.1 l.1 := by
      rcases hΓ.2.2 j j.2 l l.2 with hle | hle
      · exact hle
      · by_cases he : j.1 = l.1
        · rw [he]
          exact signLe_refl _
        · exact (not_lt_of_ge h (rank_lt_of_signLe hle (Ne.symm he))).elim
    obtain ⟨j, hj, hjmax⟩ := T.exists_max_image rank hT
    have hjS := (Finset.mem_filter.mp hj).1
    have hjw := (Finset.mem_filter.mp hj).2
    by_cases htail : (T.erase j).Nonempty
    · -- A coordinate that separates the two largest cells vanishes on the whole tail.
      obtain ⟨l, hl, hlmax⟩ := (T.erase j).exists_max_image rank htail
      have hlj := (Finset.mem_erase.mp hl).2
      have hlne : l.1 ≠ j.1 := fun he => (Finset.mem_erase.mp hl).1 (Subtype.ext he)
      obtain ⟨φ, hφl, hφj⟩ := exists_separating_functional (le_of_rank l j (hjmax l hlj)) hlne
      have ht (a : Γ) (ha : a ∈ T.erase j) : φ.1 (b a) = 0 := by
        apply (strict_zero_iff ((hb a (hΓ.2.1 a a.2)).2 φ)).mpr
        exact (le_of_rank a l (hlmax a ha) φ).elim id (fun he => he.trans hφl)
      have hsumφ : ∑ a ∈ S, w a * φ.1 (b a) = 0 := by
        rw [affine_weighted_sum φ.1 S w (fun a => b a), hw, hsum, map_zero, zero_mul, add_zero]
      rw [Finset.sum_eq_single j] at hsumφ
      · have hbφ := (mul_eq_zero.mp hsumφ).resolve_left hjw
        exact hφj ((strict_zero_iff ((hb j (hΓ.2.1 j j.2)).2 φ)).mp hbφ)
      · intro a ha haj
        by_cases hwa : w a = 0
        · simp [hwa]
        · rw [ht a (Finset.mem_erase.mpr ⟨haj, Finset.mem_filter.mpr ⟨ha, hwa⟩⟩), mul_zero]
      · exact fun h => (h hjS).elim
    · rw [Finset.sum_eq_single j] at hw
      · exact hjw hw
      · intro a ha haj
        by_contra hwa
        exact htail ⟨a, Finset.mem_erase.mpr ⟨haj, Finset.mem_filter.mpr ⟨ha, hwa⟩⟩⟩
      · exact fun h => (h hjS).elim
  let f : Γ → Γ.image b := fun t => ⟨b t, Finset.mem_image_of_mem b t.2⟩
  have hf : Function.Surjective f := by
    intro v
    obtain ⟨t, ht, he⟩ := Finset.mem_image.mp v.2
    exact ⟨⟨t, ht⟩, Subtype.ext he⟩
  let e : Γ.image b ↪ Γ := ⟨Function.surjInv hf, Function.injective_surjInv hf⟩
  have he : (fun t : Γ => b t) ∘ e = fun v : Γ.image b => (v : Ambient n) :=
    funext (fun v => congrArg Subtype.val (Function.rightInverse_surjInv hf v))
  simpa only [he] using hind.comp_embedding e


private abbrev ChainHull {n : ℕ} {α : Type*} (b : α → Ambient n) (Γ : Finset α) :=
  convexHull ℝ (Γ.image b : Set (Ambient n))

private lemma chainHull_mono {n : ℕ} {α : Type*} {b : α → Ambient n} {Γ Δ : Finset α}
    (h : Γ ⊆ Δ) : ChainHull b Γ ⊆ ChainHull b Δ :=
  convexHull_mono (Finset.coe_subset.mpr (Finset.image_subset_image h))

private lemma center_mem_chainHull {n : ℕ} {α : Type*} {b : α → Ambient n} {Γ : Finset α}
    {s : α} (hs : s ∈ Γ) : b s ∈ ChainHull b Γ :=
  subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem b hs))

private lemma chain_tail_boundary {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {Φ : Finset (Functional n)}
    {b : (Φ → Fin 3) → Ambient n}
    (hb : ∀ t, (OpenCell K Φ t).Nonempty → b t ∈ OpenCell K Φ t)
    {Γ : Finset (Φ → Fin 3)} (hΓ : CellChain K Φ Γ) {s : Φ → Fin 3}
    (hmax : ∀ t ∈ Γ, SignLe t s) [DecidableEq (Φ → Fin 3)]
    {y : Ambient n} (hy : y ∈ ChainHull b (Γ.erase s)) :
    y ∈ ClosedCell Φ s ∧ ¬ (∀ φ : Φ, StrictSignCond (s φ) φ.1 y) := by
  have hne : (Γ.erase s).Nonempty := by
    by_contra hn
    simp [ChainHull, Finset.not_nonempty_iff_eq_empty.mp hn] at hy
  have htail := chain_subset hΓ hne (Finset.erase_subset _ _)
  obtain ⟨t, ht, htmax⟩ := chain_max htail
  obtain ⟨φ, hφt, hφs⟩ := exists_separating_functional
    (hmax t (Finset.erase_subset _ _ ht)) (Finset.mem_erase.mp ht).1
  have hyt := chain_hull_subset hb htail.2.1 htmax hy
  have hyφ : φ.1 y = 0 := by
    simpa [ClosedSignCond, hφt] using hyt φ
  exact ⟨chain_hull_subset hb htail.2.1 (fun u hu => hmax u (Finset.erase_subset _ _ hu)) hy,
    fun h => hφs ((strict_zero_iff (h φ)).mp hyφ)⟩

private lemma chain_hull_top {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {Φ : Finset (Functional n)}
    {b : (Φ → Fin 3) → Ambient n}
    (hb : ∀ t, (OpenCell K Φ t).Nonempty → b t ∈ OpenCell K Φ t)
    {Γ : Finset (Φ → Fin 3)} (hΓ : CellChain K Φ Γ) {s : Φ → Fin 3} (hs : s ∈ Γ)
    (hmax : ∀ t ∈ Γ, SignLe t s) [DecidableEq (Φ → Fin 3)]
    {x : Ambient n} (hx : x ∈ ChainHull b Γ) (hout : x ∉ ChainHull b (Γ.erase s)) :
    pointSign Φ x = s ∧ (x = b s ∨ ∃ y ∈ ChainHull b (Γ.erase s),
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ AffineMap.lineMap (b s) y r = x) := by
  classical
  have hbs := (hb s (hΓ.2.1 s hs)).2
  by_cases he : x = b s
  · exact ⟨he.symm ▸ pointSign_eq hbs, Or.inl he⟩
  have hins : (Γ.image b : Set (Ambient n)) = insert (b s) ((Γ.erase s).image b : Set (Ambient n)) := by
    rw [← Finset.coe_insert, ← Finset.image_insert, Finset.insert_erase hs]
  change x ∈ convexHull ℝ (Γ.image b : Set (Ambient n)) at hx
  rw [hins] at hx
  have ht : (((Γ.erase s).image b : Finset (Ambient n)) : Set (Ambient n)).Nonempty := by
    by_contra hn
    simp [Set.not_nonempty_iff_eq_empty.mp hn, he] at hx
  rw [convexHull_insert ht] at hx
  obtain ⟨p, hp, y, hy, hx⟩ := mem_convexJoin.mp hx
  obtain rfl : p = b s := hp
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨r, hr, hline⟩ := hx
  have hr₀ : 0 < r := lt_of_le_of_ne hr.1 (fun hz => he (by simpa [← hz] using hline.symm))
  have hr₁ : r < 1 := lt_of_le_of_ne hr.2 (fun ho => by
    rw [ho, AffineMap.lineMap_apply_one] at hline
    exact hout (hline ▸ hy))
  have hyclosed := (chain_tail_boundary hb hΓ hmax hy).1
  refine ⟨pointSign_eq (fun φ => hline ▸ lineMap_strict hbs hyclosed hr₀.le hr₁ φ),
    Or.inr ⟨y, hy, r, hr₀, hr₁, hline⟩⟩

private lemma ray_endpoint_unique {n : ℕ} {Φ : Finset (Functional n)} {s : Φ → Fin 3}
    {p y z x : Ambient n} (hp : ∀ φ : Φ, StrictSignCond (s φ) φ.1 p)
    (hy : y ∈ ClosedCell Φ s) (hz : z ∈ ClosedCell Φ s)
    (hy' : ¬ ∀ φ : Φ, StrictSignCond (s φ) φ.1 y)
    (hz' : ¬ ∀ φ : Φ, StrictSignCond (s φ) φ.1 z)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hry : AffineMap.lineMap p y r = x) (htz : AffineMap.lineMap p z t = x) : y = z := by
  have recover {u : Ambient n} {a : ℝ} (ha : 0 < a) (hu : AffineMap.lineMap p u a = x)
      (c : ℝ) : AffineMap.lineMap p x (c / a) = AffineMap.lineMap p u c := by
    rw [← hu, AffineMap.lineMap_lineMap_right, div_mul_cancel₀ _ ha.ne']
  have strict_of_lt {u v : Ambient n} {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
      (had : a < d) (hu : AffineMap.lineMap p u a = x) (hv : AffineMap.lineMap p v d = x)
      (huc : u ∈ ClosedCell Φ s) : ∀ φ : Φ, StrictSignCond (s φ) φ.1 v := by
    have he : AffineMap.lineMap p u (a / d) = v := by
      have hratio : a / d / a = 1 / d := by
        field_simp
      rw [← recover ha hu (a / d), hratio, recover hd hv 1, AffineMap.lineMap_apply_one]
    rw [← he]
    exact lineMap_strict hp huc (div_nonneg ha.le hd.le) ((div_lt_one hd).2 had)
  have he : r = t := le_antisymm
    (le_of_not_gt (fun h => hy' (strict_of_lt ht hr h htz hry hz)))
    (le_of_not_gt (fun h => hz' (strict_of_lt hr ht h hry htz hy)))
  have hyx := recover hr hry 1
  have hzx := recover ht htz 1
  rw [AffineMap.lineMap_apply_one, he] at hyx
  rw [AffineMap.lineMap_apply_one] at hzx
  exact hyx.symm.trans hzx

private lemma cellChain_inter {n : ℕ}
    (K₁ : Set (EuclideanSpace ℝ (Fin n))) (Φ : Finset (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ))
    (b : (Φ → Fin 3) → EuclideanSpace ℝ (Fin n))
    (hb : ∀ s, (OpenCell K₁ Φ s).Nonempty → b s ∈ OpenCell K₁ Φ s)
    {Γ₁ Γ₂ : Finset (Φ → Fin 3)} (hΓ₁ : CellChain K₁ Φ Γ₁) (hΓ₂ : CellChain K₁ Φ Γ₂)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x ∈ convexHull ℝ ((Γ₁.image b : Finset (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))
    (hx₂ : x ∈ convexHull ℝ ((Γ₂.image b : Finset (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) :
    (Γ₁ ∩ Γ₂).Nonempty ∧
      x ∈ convexHull ℝ (((Γ₁ ∩ Γ₂).image b : Finset (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  let goal (Γ Δ : Finset (Φ → Fin 3)) (x : Ambient n) :=
    (Γ ∩ Δ).Nonempty ∧ x ∈ ChainHull b (Γ ∩ Δ)
  have mono {Γ Δ Γ' Δ' : Finset (Φ → Fin 3)} (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ')
      {x : Ambient n} (h : goal Γ Δ x) : goal Γ' Δ' x := by
    have hsub : Γ ∩ Δ ⊆ Γ' ∩ Δ' := Finset.inter_subset_inter hΓ hΔ
    exact ⟨h.1.mono hsub, chainHull_mono hsub h.2⟩
  change goal Γ₁ Γ₂ x
  have main (k : ℕ) : ∀ (Γ Δ : Finset (Φ → Fin 3)), Γ.card + Δ.card = k →
      CellChain K₁ Φ Γ → CellChain K₁ Φ Δ →
      ∀ x ∈ ChainHull b Γ, x ∈ ChainHull b Δ → goal Γ Δ x := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro Γ Δ hk hΓ hΔ x hx hx'
      obtain ⟨s, hs, hsmax⟩ := chain_max hΓ
      obtain ⟨t, ht, htmax⟩ := chain_max hΔ
      have hΓlt := Finset.card_erase_lt_of_mem hs
      have hΔlt := Finset.card_erase_lt_of_mem ht
      have nonempty_of_mem {T : Finset (Φ → Fin 3)} {y : Ambient n}
          (hy : y ∈ ChainHull b T) : T.Nonempty := by
        by_contra hn
        simp [ChainHull, Finset.not_nonempty_iff_eq_empty.mp hn] at hy
      by_cases hxt : x ∈ ChainHull b (Γ.erase s)
      · exact mono (Finset.erase_subset _ _) (Finset.Subset.refl _)
          (ih _ (by omega) _ _ rfl
            (chain_subset hΓ (nonempty_of_mem hxt) (Finset.erase_subset _ _)) hΔ x hxt hx')
      by_cases hxt' : x ∈ ChainHull b (Δ.erase t)
      · exact mono (Finset.Subset.refl _) (Finset.erase_subset _ _)
          (ih _ (by omega) _ _ rfl hΓ
            (chain_subset hΔ (nonempty_of_mem hxt') (Finset.erase_subset _ _)) x hx hxt')
      -- The sign of x identifies the common largest cell once neither tail contains x.
      obtain ⟨hxs, hrepr⟩ := chain_hull_top hb hΓ hs hsmax hx hxt
      obtain ⟨hxtop, hrepr'⟩ := chain_hull_top hb hΔ ht htmax hx' hxt'
      have hst := hxs.symm.trans hxtop
      rw [← hst] at ht htmax hΔlt hrepr'
      have hmem : s ∈ Γ ∩ Δ := Finset.mem_inter.mpr ⟨hs, ht⟩
      have hcenter := center_mem_chainHull (b := b) hmem
      by_cases he : x = b s
      · exact ⟨⟨s, hmem⟩, he.symm ▸ hcenter⟩
      obtain ⟨y, hy, r, hr, hr', hry⟩ := hrepr.resolve_left he
      obtain ⟨z, hz, t, ht₀, _, htz⟩ := hrepr'.resolve_left he
      have hyb := chain_tail_boundary hb hΓ hsmax hy
      have hzb := chain_tail_boundary hb hΔ htmax hz
      have heyz := ray_endpoint_unique (hb s (hΓ.2.1 s hs)).2 hyb.1 hzb.1 hyb.2 hzb.2 hr ht₀ hry htz
      subst z
      have hycommon := mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
        (ih _ (by omega) _ _ rfl
          (chain_subset hΓ (nonempty_of_mem hy) (Finset.erase_subset _ _))
          (chain_subset hΔ (nonempty_of_mem hz) (Finset.erase_subset _ _)) y hy hz)
      exact ⟨⟨s, hmem⟩, hry ▸ (convex_convexHull ℝ _).segment_subset hcenter hycommon.2
        (lineMap_mem_segment ℝ _ _ ⟨hr.le, hr'.le⟩)⟩
  exact main _ Γ₁ Γ₂ rfl hΓ₁ hΓ₂ x hx₁ hx₂

private lemma ray_to_boundary {n : ℕ} {Φ : Finset (Functional n)} {s : Φ → Fin 3}
    {p x : Ambient n} (hp : ∀ φ : Φ, StrictSignCond (s φ) φ.1 p) (hx : x ∈ ClosedCell Φ s)
    (hne : x ≠ p) (hbdd : Bornology.IsBounded (ClosedCell Φ s)) :
    ∃ r : ℝ, 1 ≤ r ∧ AffineMap.lineMap p x r ∈ ClosedCell Φ s ∧
      ¬ (∀ φ : Φ, StrictSignCond (s φ) φ.1 (AffineMap.lineMap p x r)) := by
  let L : ℝ →ᵃ[ℝ] Ambient n := AffineMap.lineMap p x
  let A := L ⁻¹' ClosedCell Φ s
  have hA₁ : (1 : ℝ) ∈ A := by simpa [A, L] using hx
  have hc : IsClosed A :=
    (closedCell_isClosed Φ s).preimage L.continuous_of_finiteDimensional
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall p).mp hbdd
  have hnorm : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hbound : BddAbove A := by
    refine ⟨max 0 (R / ‖x - p‖), fun t ht => ?_⟩
    by_cases h : 0 ≤ t
    · apply (le_max_right _ _).trans' ((le_div_iff₀ hnorm).mpr ?_)
      have htR := Metric.mem_closedBall.mp (hR ht)
      change dist (AffineMap.lineMap p x t) p ≤ R at htR
      rwa [dist_eq_norm, AffineMap.lineMap_apply_module', add_sub_cancel_right,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg h] at htR
    · exact (le_of_not_ge h).trans (le_max_left _ _)
  -- Closedness gives a last point on the ray. Strict inequalities would allow it to extend.
  obtain ⟨hAr, hmax⟩ := hc.isGreatest_csSup ⟨1, hA₁⟩ hbound
  refine ⟨sSup A, hmax hA₁, hAr, ?_⟩
  intro hstrict
  let B : Set ℝ := ⋂ φ : {φ : Φ // s φ ≠ 0}, {t | StrictSignCond (s φ.1) φ.1.1 (L t)}
  have hB : IsOpen B := by
    apply isOpen_iInter_of_finite
    intro φ
    have hcφ := φ.1.1.continuous_of_finiteDimensional.comp L.continuous_of_finiteDimensional
    have hneφ := φ.2
    generalize s φ.1 = a at hneφ ⊢
    fin_cases a
    · exact (hneφ rfl).elim
    · exact isOpen_lt continuous_const hcφ
    · exact isOpen_lt hcφ continuous_const
  have hrB : sSup A ∈ B := Set.mem_iInter.mpr (fun φ => hstrict φ.1)
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hB.mem_nhds hrB)
  obtain ⟨t, hrt, htu⟩ := exists_between hu
  have htB := Set.mem_iInter.mp (hsub ⟨hl.trans hrt, htu⟩)
  have htA : t ∈ A := by
    change L t ∈ ClosedCell Φ s
    intro φ
    by_cases hφ : s φ = 0
    · have hpφ := (strict_zero_iff (hp φ)).mpr hφ
      have hxφ : φ.1 x = 0 := by simpa [ClosedSignCond, hφ] using hx φ
      apply closed_of_zero _
      simp [L, AffineMap.apply_lineMap, hpφ, hxφ]
    · exact strict_to_closed (htB ⟨φ, hφ⟩)
  exact (not_lt_of_ge (hmax htA) hrt)

private lemma mem_convexHull_cellChain_of_mem_closedCell {n : ℕ}
    (K₁ : Set (EuclideanSpace ℝ (Fin n))) (Φ : Finset (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ))
    (b : (Φ → Fin 3) → EuclideanSpace ℝ (Fin n))
    (hb : ∀ s, (OpenCell K₁ Φ s).Nonempty → b s ∈ OpenCell K₁ Φ s)
    (hsub_poly : ∀ s, (OpenCell K₁ Φ s).Nonempty → ClosedCell Φ s ⊆ K₁)
    (hbdd : ∀ s, (OpenCell K₁ Φ s).Nonempty → Bornology.IsBounded (ClosedCell Φ s)) :
    ∀ (k : ℕ) (s : Φ → Fin 3),
      (OpenCell K₁ Φ s).Nonempty →
      (Finset.univ.filter (fun φ : Φ => s φ ≠ 0)).card ≤ k →
      ∀ x ∈ ClosedCell Φ s,
        ∃ Γ : Finset (Φ → Fin 3),
          CellChain K₁ Φ Γ ∧
          (∀ t ∈ Γ, SignLe t s) ∧
          x ∈ convexHull ℝ ((Γ.image b : Finset (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro s hs hk x hx
    by_cases he : x = b s
    · refine ⟨{s}, ⟨Finset.singleton_nonempty _, ?_, ?_⟩, ?_, ?_⟩
      · simpa using hs
      · simp [signLe_refl]
      · simp [signLe_refl]
      · exact he.symm ▸ center_mem_chainHull (Finset.mem_singleton_self s)
    obtain ⟨r, hr, hy, hy'⟩ := ray_to_boundary (hb s hs).2 hx he (hbdd s hs)
    let y := AffineMap.lineMap (b s) x r
    let t := pointSign Φ y
    have hts : SignLe t s := pointSign_le hy
    have htne : t ≠ s := by
      intro h
      have hsign : ∀ φ : Φ, StrictSignCond (t φ) φ.1 y := strict_pointSign Φ y
      rw [h] at hsign
      exact hy' hsign
    have htk := (rank_lt_of_signLe hts htne).trans_le hk
    have htopen : y ∈ OpenCell K₁ Φ t := ⟨hsub_poly s hs hy, strict_pointSign Φ y⟩
    have hyCell : y ∈ ClosedCell Φ t :=
      closed_of_strict (signLe_refl _) (strict_pointSign Φ y)
    obtain ⟨Γ, hΓ, hΓt, hyΓ⟩ := ih _ htk t ⟨y, htopen⟩ le_rfl y hyCell
    have hΓs : ∀ u ∈ Γ, SignLe u s := fun u hu => signLe_trans (hΓt u hu) hts
    have hchain : CellChain K₁ Φ (insert s Γ) := by
      refine ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with heq | hu
        · exact heq.symm ▸ hs
        · exact hΓ.2.1 u hu
      · intro u hu v hv
        rcases Finset.mem_insert.mp hu with heq | hu
        · rw [heq]
          rcases Finset.mem_insert.mp hv with heq' | hv
          · rw [heq']
            exact Or.inl (signLe_refl _)
          · exact Or.inr (hΓs v hv)
        · rcases Finset.mem_insert.mp hv with heq | hv
          · rw [heq]
            exact Or.inl (hΓs u hu)
          · exact hΓ.2.2 u hu v hv
    refine ⟨insert s Γ, hchain, fun u hu => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hu with heq | hu
      · rw [heq]
        exact signLe_refl _
      · exact hΓs u hu
    · have hsegment := (convex_convexHull ℝ _).segment_subset
        (center_mem_chainHull (b := b) (Finset.mem_insert_self s Γ))
        (chainHull_mono (Finset.subset_insert s Γ) hyΓ)
        (lineMap_mem_segment ℝ (b s) y
          ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ hr⟩)
      simpa only [y, AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ (show r ≠ 0 by linarith),
        AffineMap.lineMap_apply_one] using hsegment

private lemma simplex_eq_of_vertices {n : ℕ} {σ τ : Simplex n} (h : σ.vertices = τ.vertices) :
    σ = τ := by
  cases σ
  cases τ
  cases h
  rfl

/-- The chain complex of a sign-cell decomposition of a set `X`, for an arbitrary choice
`b` of points in the nonempty open cells. -/
private lemma exists_chainComplex {n : ℕ} (X : Set (Ambient n)) (Φ : Finset (Functional n))
    (b : (Φ → Fin 3) → Ambient n)
    (hb : ∀ s, (OpenCell X Φ s).Nonempty → b s ∈ OpenCell X Φ s)
    (hsub : ∀ s, (OpenCell X Φ s).Nonempty → ClosedCell Φ s ⊆ X)
    (hbdd : ∀ s, (OpenCell X Φ s).Nonempty → Bornology.IsBounded (ClosedCell Φ s)) :
    ∃ K : EuclideanComplex n, K.IsFinite ∧ K.polyhedron = X ∧
      (∀ σ ∈ K.simplices, ∃ Γ, CellChain X Φ Γ ∧ σ.vertices = Γ.image b) ∧
      (∀ Γ, CellChain X Φ Γ → ∃ σ ∈ K.simplices, σ.vertices = Γ.image b) := by
  classical
  let chainSimplex (Γ : Finset (Φ → Fin 3)) (hΓ : CellChain X Φ Γ) : Simplex n :=
    ⟨Γ.image b, hΓ.1.image b, cellChain_affineIndep X Φ b hb hΓ⟩
  let S : Set (Simplex n) := Set.range
    (fun Γ : {Γ // CellChain X Φ Γ} => chainSimplex Γ.1 Γ.2)
  have hfin : S.Finite := Set.finite_range _
  let : Finite S := hfin
  have memS (Γ : Finset (Φ → Fin 3)) (hΓ : CellChain X Φ Γ) : chainSimplex Γ hΓ ∈ S :=
    ⟨⟨Γ, hΓ⟩, rfl⟩
  let K : EuclideanComplex n := {
    simplices := S
    locallyFinite := locallyFinite_of_finite _
    face_closed := by
      intro σ τ hσ hface
      obtain ⟨⟨Γ, hΓ⟩, rfl⟩ := hσ
      let Δ := Γ.filter (fun t => b t ∈ τ.vertices)
      have him : Δ.image b = τ.vertices := by
        ext v
        constructor
        · intro hv
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
          exact (Finset.mem_filter.mp ht).2
        · intro hv
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (hface hv)
          exact Finset.mem_image_of_mem b (Finset.mem_filter.mpr ⟨ht, hv⟩)
      have hΔ : CellChain X Φ Δ := chain_subset hΓ
        (Finset.Nonempty.of_image (him ▸ τ.nonempty)) (Finset.filter_subset _ _)
      have hτ : chainSimplex Δ hΔ = τ := simplex_eq_of_vertices him
      exact hτ ▸ memS Δ hΔ
    inter_face := by
      intro σ τ hσ hτ hne
      obtain ⟨⟨Γ, hΓ⟩, rfl⟩ := hσ
      obtain ⟨⟨Δ, hΔ⟩, rfl⟩ := hτ
      obtain ⟨x, hx, hx'⟩ := hne
      have hI := (cellChain_inter X Φ b hb hΓ hΔ hx hx').1
      have hchain := chain_subset hΓ hI Finset.inter_subset_left
      refine ⟨chainSimplex (Γ ∩ Δ) hchain, memS _ hchain,
        Finset.image_subset_image Finset.inter_subset_left,
        Finset.image_subset_image Finset.inter_subset_right, ?_⟩
      exact (Set.subset_inter (chainHull_mono Finset.inter_subset_left)
        (chainHull_mono Finset.inter_subset_right)).antisymm
          (fun y hy => (cellChain_inter X Φ b hb hΓ hΔ hy.1 hy.2).2)
  }
  have hpoly : K.polyhedron = X := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨σ, hσ, hxσ⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨⟨Γ, hΓ⟩, rfl⟩ := hσ
      obtain ⟨s, hs, hmax⟩ := chain_max hΓ
      exact hsub s (hΓ.2.1 s hs) (chain_hull_subset hb hΓ.2.1 hmax hxσ)
    · intro x hx
      let s := pointSign Φ x
      have hs : (OpenCell X Φ s).Nonempty := ⟨x, hx, strict_pointSign Φ x⟩
      have hxcell : x ∈ ClosedCell Φ s :=
        closed_of_strict (signLe_refl _) (strict_pointSign Φ x)
      obtain ⟨Γ, hΓ, _, hxΓ⟩ := mem_convexHull_cellChain_of_mem_closedCell
        X Φ b hb hsub hbdd _ s hs le_rfl x hxcell
      exact Set.mem_iUnion₂.mpr ⟨chainSimplex Γ hΓ, memS Γ hΓ, hxΓ⟩
  refine ⟨K, hfin, hpoly, ?_, fun Γ hΓ => ⟨chainSimplex Γ hΓ, memS Γ hΓ, rfl⟩⟩
  intro σ hσ
  obtain ⟨⟨Γ, hΓ⟩, rfl⟩ := hσ
  exact ⟨Γ, hΓ, rfl⟩

/-- The carrier of a chain simplex lies in the closed cell of the top of the chain. -/
private lemma chain_carrier_subset {n : ℕ} {X : Set (Ambient n)} {Φ : Finset (Functional n)}
    {b : (Φ → Fin 3) → Ambient n}
    (hb : ∀ s, (OpenCell X Φ s).Nonempty → b s ∈ OpenCell X Φ s)
    {Γ : Finset (Φ → Fin 3)} (hΓ : CellChain X Φ Γ) :
    ∃ s ∈ Γ, convexHull ℝ (Γ.image b : Set (Ambient n)) ⊆ ClosedCell Φ s := by
  obtain ⟨s, hs, hmax⟩ := chain_max hΓ
  exact ⟨s, hs, chain_hull_subset hb hΓ.2.1 hmax⟩

/-! ### The standard-simplex realization -/

/-- `Σ zᵢ vᵢ`, a linear map `ℝᴺ → ℝᵏ`. -/
private def stdQ {N k : ℕ} (v : Fin N → Ambient k) : Ambient N →ₗ[ℝ] Ambient k where
  toFun z := ∑ i, z i • v i
  map_add' z w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c z := by simp [Finset.smul_sum, smul_smul]

private lemma stdQ_apply {N k : ℕ} (v : Fin N → Ambient k) (z : Ambient N) :
    stdQ v z = ∑ i, z i • v i := rfl

/-- Probability vectors supported on `U`. -/
private def Supp {N : ℕ} (U : Finset (Fin N)) : Set (Ambient N) :=
  {z | (∀ j, j ∉ U → z j = 0) ∧ (∀ i, 0 ≤ z i) ∧ ∑ i, z i = 1}

private lemma supp_convex {N : ℕ} (U : Finset (Fin N)) : Convex ℝ (Supp U) := by
  intro z hz w hw a c ha hc hac
  refine ⟨fun j hj => ?_, fun i => ?_, ?_⟩
  · simp [hz.1 j hj, hw.1 j hj]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hz.2.1 i)) (mul_nonneg hc (hw.2.1 i))
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hz.2.2, hw.2.2, mul_one, hac]

private lemma sum_eq_sum_supp {N : ℕ} {U : Finset (Fin N)} {β : Type*} [AddCommMonoid β]
    (f : Fin N → β) (h : ∀ j, j ∉ U → f j = 0) : ∑ i ∈ U, f i = ∑ i, f i :=
  Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => h j hj)

private lemma affine_stdQ {N k l : ℕ} (v : Fin N → Ambient k) (A : Ambient k →ᵃ[ℝ] Ambient l)
    (z : Ambient N) (hz : ∑ i, z i = 1) : A (stdQ v z) = stdQ (fun i => A (v i)) z := by
  have hdec (u : Ambient k) : A u = A.linear u + A 0 := congrFun A.decomp u
  rw [stdQ_apply, stdQ_apply, hdec, map_sum]
  simp only [map_smul, hdec (v _), smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hz,
    one_smul]

/-- Affine independence of `v` on `U` forces a weight vector supported on `U`, of total
weight `0` and with `Σ dᵢ vᵢ = 0`, to vanish. -/
private lemma eq_zero_of_stdQ {N k : ℕ} (v : Fin N → Ambient k) (U : Finset (Fin N))
    (hind : AffineIndependent ℝ (fun i : U => v i)) (d : Ambient N)
    (hsupp : ∀ j, j ∉ U → d j = 0) (hsum : ∑ i, d i = 0) (hQ : stdQ v d = 0) : d = 0 := by
  classical
  have h0 : ∑ i : U, d i = 0 := by
    rw [Finset.sum_coe_sort U (fun i => d i), sum_eq_sum_supp _ hsupp, hsum]
  have h1 : ∑ i : U, d i • v i = 0 := by
    rw [Finset.sum_coe_sort U (fun i => d i • v i),
      sum_eq_sum_supp (fun i => d i • v i) (fun j hj => by simp [hsupp j hj])]
    exact hQ
  ext j
  by_cases hj : j ∈ U
  · exact hind.eq_zero_of_sum_eq_zero (s := Finset.univ) (w := fun i : U => d i) h0 h1 (⟨j, hj⟩ : U)
      (Finset.mem_univ _)
  · simpa using hsupp j hj

open Classical in
/-- Indices of the vertices of `σ`. -/
private noncomputable def idx {N n : ℕ} (vt : Fin N → Ambient n) (σ : Simplex n) : Finset (Fin N) :=
  Finset.univ.filter (fun i => vt i ∈ σ.vertices)

private lemma idx_image {N n : ℕ} (vt : Fin N → Ambient n) (σ : Simplex n)
    (hcov : ∀ v ∈ σ.vertices, ∃ i, vt i = v) : (idx vt σ).image vt = σ.vertices := by
  ext v
  simp only [idx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hv
    obtain ⟨i, rfl⟩ := hcov v hv
    exact ⟨i, hv, rfl⟩

private lemma idx_affineIndep {N n : ℕ} (vt : Fin N → Ambient n) (hinj : Function.Injective vt)
    (σ : Simplex n) : AffineIndependent ℝ (fun i : idx vt σ => vt i) := by
  let f : idx vt σ ↪ σ.vertices :=
    ⟨fun i => ⟨vt i, (Finset.mem_filter.mp i.2).2⟩, fun i j h =>
      Subtype.ext (hinj (congrArg Subtype.val h))⟩
  exact σ.affineIndep.comp_embedding f

private lemma idx_mono {N n : ℕ} (vt : Fin N → Ambient n) {τ σ : Simplex n}
    (h : τ.IsFace σ) : idx vt τ ⊆ idx vt σ := by
  intro i hi
  simp only [idx, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact h hi

private lemma stdQ_mem_carrier {N n : ℕ} (vt : Fin N → Ambient n) (σ : Simplex n)
    {z : Ambient N} (hz : z ∈ Supp (idx vt σ)) : stdQ vt z ∈ σ.carrier := by
  rw [stdQ_apply, ← sum_eq_sum_supp (U := idx vt σ) (fun i => z i • vt i)
    (fun j hj => by simp [hz.1 j hj])]
  apply (convex_convexHull ℝ _).sum_mem (fun i _ => hz.2.1 i)
  · rw [sum_eq_sum_supp (U := idx vt σ) (fun i => z i) hz.1]
    exact hz.2.2
  · intro i hi
    exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mp hi).2)

private lemma exists_supp_of_mem_carrier {N n : ℕ} (vt : Fin N → Ambient n)
    (hinj : Function.Injective vt) (σ : Simplex n)
    (hcov : ∀ v ∈ σ.vertices, ∃ i, vt i = v) {x : Ambient n} (hx : x ∈ σ.carrier) :
    ∃ z ∈ Supp (idx vt σ), stdQ vt z = x := by
  classical
  obtain ⟨w, hw0, hw1, hwx⟩ := (Finset.mem_convexHull' (R := ℝ)).mp hx
  let z : Ambient N := (WithLp.equiv 2 (Fin N → ℝ)).symm
    (fun i => if i ∈ idx vt σ then w (vt i) else 0)
  have hz (i : Fin N) : z i = if i ∈ idx vt σ then w (vt i) else 0 := by simp [z]
  have himg := idx_image vt σ hcov
  have hsum (f : Ambient n → Ambient n) :
      ∑ i, z i • f (vt i) = ∑ v ∈ σ.vertices, w v • f v := by
    rw [← himg, Finset.sum_image (fun i _ j _ h => hinj h),
      ← sum_eq_sum_supp (U := idx vt σ) (fun i => z i • f (vt i))
        (fun j hj => by simp [hz, hj])]
    exact Finset.sum_congr rfl (fun i hi => by simp [hz, hi])
  refine ⟨z, ⟨fun j hj => by simp [hz, hj], fun i => ?_, ?_⟩, ?_⟩
  · rw [hz]
    split_ifs with hi
    · exact hw0 _ (Finset.mem_filter.mp hi).2
    · exact le_rfl
  · rw [← hw1, ← himg, Finset.sum_image (fun i _ j _ h => hinj h),
      ← sum_eq_sum_supp (U := idx vt σ) (fun i => z i) (fun j hj => by simp [hz, hj])]
    exact Finset.sum_congr rfl (fun i hi => by simp [hz, hi])
  · rw [stdQ_apply, ← hwx]
    exact hsum id

private lemma stdQ_injOn {N n : ℕ} (vt : Fin N → Ambient n) (hinj : Function.Injective vt)
    (L : EuclideanComplex n) (hcov : ∀ σ ∈ L.simplices, ∀ v ∈ σ.vertices, ∃ i, vt i = v)
    {σ σ' : Simplex n} (hσ : σ ∈ L.simplices) (hσ' : σ' ∈ L.simplices)
    {z z' : Ambient N} (hz : z ∈ Supp (idx vt σ)) (hz' : z' ∈ Supp (idx vt σ'))
    (heq : stdQ vt z = stdQ vt z') : z = z' := by
  have hp : (stdQ vt z) ∈ σ.carrier ∩ σ'.carrier :=
    ⟨stdQ_mem_carrier vt σ hz, heq ▸ stdQ_mem_carrier vt σ' hz'⟩
  obtain ⟨τ, hτ, hτσ, hτσ', hτcar⟩ := L.inter_face hσ hσ' ⟨_, hp⟩
  obtain ⟨w, hw, hwq⟩ := exists_supp_of_mem_carrier vt hinj τ (hcov τ hτ) (hτcar ▸ hp)
  have key (ρ : Simplex n) (hρτ : τ.IsFace ρ) (u : Ambient N) (hu : u ∈ Supp (idx vt ρ))
      (hq : stdQ vt u = stdQ vt w) : u = w := by
    have := eq_zero_of_stdQ vt (idx vt ρ) (idx_affineIndep vt hinj ρ) (u - w)
      (fun j hj => by
        simp [hu.1 j hj, hw.1 j (fun h => hj (idx_mono vt hρτ h))])
      (by simp [Finset.sum_sub_distrib, hu.2.2, hw.2.2])
      (by rw [map_sub, hq, sub_self])
    exact sub_eq_zero.mp this
  rw [key σ hτσ z hz hwq.symm, key σ' hτσ' z' hz' (heq ▸ hwq.symm)]

/-! ### Coordinate functionals and the lifting lemma -/

private def coordF {N : ℕ} (i : Fin N) : Functional N where
  toFun z := z i
  linear :=
    { toFun := fun z => z i
      map_add' := fun z w => by simp
      map_smul' := fun c z => by simp }
  map_vadd' p v := by
    show (v + p) i = v i + p i
    simp

private def sumF {N : ℕ} : Functional N where
  toFun z := ∑ i, z i - 1
  linear :=
    { toFun := fun z => ∑ i, z i
      map_add' := fun z w => by simp [Finset.sum_add_distrib]
      map_smul' := fun c z => by simp [Finset.mul_sum] }
  map_vadd' p v := by simp [Finset.sum_add_distrib]; ring

@[simp] private lemma coordF_apply {N : ℕ} (i : Fin N) (z : Ambient N) : coordF i z = z i := rfl
@[simp] private lemma sumF_apply {N : ℕ} (z : Ambient N) : sumF z = ∑ i, z i - 1 := rfl

private lemma strict_transfer {n : ℕ} {a : Fin 3} {ψ : Functional n} {x₁ x : Ambient n}
    (h0 : ψ x₁ = 0 → ψ x = 0) (hp : 0 < ψ x₁ → 0 < ψ x) (hn : ψ x₁ < 0 → ψ x < 0)
    (h : StrictSignCond a ψ x₁) : StrictSignCond a ψ x := by
  fin_cases a
  · exact h0 h
  · exact hp h
  · exact hn h

/-- Points of an open sign cell can be pushed slightly beyond any other point of the cell. -/
private lemma exists_extend_in_cell {m : ℕ} (Φ : Finset (Functional m)) (t : Φ → Fin 3)
    {y₁ y : Ambient m} (h₁ : ∀ φ : Φ, StrictSignCond (t φ) φ.1 y₁)
    (h : ∀ φ : Φ, StrictSignCond (t φ) φ.1 y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ φ : Φ, StrictSignCond (t φ) φ.1 (AffineMap.lineMap y₁ y (1 + ε)) := by
  have hval (φ : Φ) (ε : ℝ) : φ.1 (AffineMap.lineMap y₁ y (1 + ε)) =
      φ.1 y + ε * (φ.1 y - φ.1 y₁) := by
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
    ring
  have hev : ∀ φ : Φ, ∀ᶠ ε in nhds (0 : ℝ),
      StrictSignCond (t φ) φ.1 (AffineMap.lineMap y₁ y (1 + ε)) := by
    intro φ
    have hc : Continuous fun ε : ℝ => φ.1 y + ε * (φ.1 y - φ.1 y₁) := by fun_prop
    have h1 := h₁ φ
    have h2 := h φ
    generalize t φ = a at h1 h2 ⊢
    fin_cases a
    · simp only [StrictSignCond] at h1 h2
      exact Filter.Eventually.of_forall fun ε => by
        simp only [StrictSignCond]
        rw [hval, h1, h2]; ring
    · simp only [StrictSignCond] at h2
      exact (hc.continuousAt.eventually (lt_mem_nhds (by simpa using h2))).mono
        fun ε hε => by simp only [StrictSignCond]; rw [hval]; exact hε
    · simp only [StrictSignCond] at h2
      exact (hc.continuousAt.eventually (gt_mem_nhds (by simpa using h2))).mono
        fun ε hε => by simp only [StrictSignCond]; rw [hval]; exact hε
  have hall := Filter.eventually_all.mpr hev
  obtain ⟨δ, hδ, hδall⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨δ / 2, by positivity, hδall ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  linarith

private lemma single_mem_supp {N : ℕ} {U : Finset (Fin N)} {i : Fin N} (hi : i ∈ U) :
    EuclideanSpace.single i (1 : ℝ) ∈ Supp U := by
  refine ⟨fun j hj => ?_, fun j => ?_, ?_⟩
  · have : j ≠ i := fun h => hj (h ▸ hi)
    simp [PiLp.single_apply, this]
  · simp only [PiLp.single_apply]
    split_ifs <;> norm_num
  · simp [PiLp.single_apply]

private lemma stdQ_single {N k : ℕ} (v : Fin N → Ambient k) (i : Fin N) :
    stdQ v (EuclideanSpace.single i (1 : ℝ)) = v i := by
  simp [stdQ_apply, PiLp.single_apply]

/-- **Lifting lemma.** Every point `y` of the target cell lying under a domain cell has a
preimage in that domain cell. -/
private lemma exists_preimage_in_cell {N m : ℕ} (hv : Fin N → Ambient m)
    (Φ_T : Finset (Functional m)) (Φ_D : Finset (Functional N))
    (X : Set (Ambient N)) (Y : Set (Ambient m))
    (hcara : ∀ σ : Simplex m, (σ.vertices : Set (Ambient m)) ⊆ Set.range hv →
      ∃ Φ_eq Φ_ge, Φ_eq ⊆ Φ_T ∧ Φ_ge ⊆ Φ_T ∧
        ∀ x, x ∈ σ.carrier ↔ (∀ φ ∈ Φ_eq, φ x = 0) ∧ (∀ φ ∈ Φ_ge, 0 ≤ φ x))
    (hmemD : ∀ φ ∈ Φ_T, φ.comp (stdQ hv).toAffineMap ∈ Φ_D)
    (hcases : ∀ ψ ∈ Φ_D, (∃ i, ψ = coordF i) ∨ ψ = sumF ∨
      ∃ φ ∈ Φ_T, ψ = φ.comp (stdQ hv).toAffineMap)
    (hX : ∀ x₁ ∈ X, ∀ x : Ambient N, (∀ j, x₁ j = 0 → x j = 0) → (∀ i, 0 ≤ x i) →
      ∑ i, x i = 1 → x ∈ X)
    (hXsupp : ∀ x ∈ X, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1)
    (s : Φ_D → Fin 3) {x₁ : Ambient N} (hx₁ : x₁ ∈ OpenCell X Φ_D s) {y : Ambient m}
    (hy : y ∈ OpenCell Y Φ_T (fun φ => s ⟨_, hmemD φ.1 φ.2⟩)) :
    ∃ x ∈ OpenCell X Φ_D s, stdQ hv x = y := by
  classical
  let P := stdQ hv
  let t : Φ_T → Fin 3 := fun φ => s ⟨_, hmemD φ.1 φ.2⟩
  obtain ⟨hx₁nn, hx₁sum⟩ := hXsupp x₁ hx₁.1
  -- signs of `P x₁`
  have hy₁ : ∀ φ : Φ_T, StrictSignCond (t φ) φ.1 (P x₁) := fun φ =>
    hx₁.2 ⟨_, hmemD φ.1 φ.2⟩
  obtain ⟨ε, hε, hy'⟩ := exists_extend_in_cell Φ_T t hy₁ hy.2
  set y' := AffineMap.lineMap (P x₁) y (1 + ε) with hy'def
  -- the support of `x₁`
  let U : Finset (Fin N) := Finset.univ.filter (fun i => x₁ i ≠ 0)
  have hx₁U : x₁ ∈ Supp U := ⟨fun j hj => by simpa [U] using hj, hx₁nn, hx₁sum⟩
  -- `convexHull (hv '' U) ⊆ P '' Supp U`
  have hhull : convexHull ℝ (hv '' (U : Set (Fin N))) ⊆ P '' Supp U := by
    apply convexHull_min _ ((supp_convex U).linear_image P)
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨_, single_mem_supp hi, stdQ_single hv i⟩
  have hPx₁ : P x₁ ∈ convexHull ℝ (hv '' (U : Set (Fin N))) := by
    change ∑ i, x₁ i • hv i ∈ _
    rw [← sum_eq_sum_supp (U := U) (fun i => x₁ i • hv i)
      (fun j hj => by simp [hx₁U.1 j hj])]
    apply (convex_convexHull ℝ _).sum_mem (fun i _ => hx₁nn i)
    · rw [sum_eq_sum_supp (U := U) (fun i => x₁ i) hx₁U.1]
      exact hx₁sum
    · intro i hi
      exact subset_convexHull ℝ _ ⟨i, hi, rfl⟩
  -- Carathéodory: `P x₁` lies in a simplex spanned by image points; so does `y'`
  have hy'mem : y' ∈ convexHull ℝ (hv '' (U : Set (Fin N))) := by
    rw [convexHull_eq_union] at hPx₁
    simp only [Set.mem_iUnion] at hPx₁
    obtain ⟨T, hTU, hTind, hT⟩ := hPx₁
    have hTne : T.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne] at hT
    let σT : Simplex m := ⟨T, hTne, hTind⟩
    obtain ⟨Φ_eq, Φ_ge, heq, hge, hcut⟩ := hcara σT
      (fun v hv' => by obtain ⟨i, _, rfl⟩ := hTU hv'; exact ⟨i, rfl⟩)
    have h0 := (hcut (P x₁)).mp hT
    have hy'T : y' ∈ σT.carrier := by
      rw [hcut]
      refine ⟨fun φ hφ => ?_, fun φ hφ => ?_⟩
      · have ha := hy₁ ⟨φ, heq hφ⟩
        have hb := hy' ⟨φ, heq hφ⟩
        have hz := (strict_zero_iff ha).mp (h0.1 φ hφ)
        rw [hz] at hb
        exact hb
      · have ha := hy₁ ⟨φ, hge hφ⟩
        have hb := hy' ⟨φ, hge hφ⟩
        have hn : 0 ≤ φ (P x₁) := h0.2 φ hφ
        change 0 ≤ φ y'
        generalize t ⟨φ, hge hφ⟩ = a at ha hb
        fin_cases a
        · simp only [StrictSignCond] at hb; exact le_of_eq hb.symm
        · simp only [StrictSignCond] at hb; exact le_of_lt hb
        · simp only [StrictSignCond] at ha; exact absurd hn (not_le.mpr ha)
    exact convexHull_mono hTU hy'T
  obtain ⟨x₃, hx₃, hPx₃⟩ := hhull hy'mem
  -- the preimage
  let r : ℝ := (1 + ε)⁻¹
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  let x := AffineMap.lineMap x₁ x₃ r
  have hxval (i : Fin N) : x i = (1 - r) * x₁ i + r * x₃ i := by
    simp only [x, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hPx : P x = y := by
    have : P x = AffineMap.lineMap (P x₁) (P x₃) r := by
      simp only [x]
      exact P.toAffineMap.apply_lineMap x₁ x₃ r
    rw [this, hPx₃, hy'def, AffineMap.lineMap_lineMap_right,
      inv_mul_cancel₀ (by positivity : (1 + ε) ≠ 0), AffineMap.lineMap_apply_one]
  have hx₃0 : ∀ j, x₁ j = 0 → x₃ j = 0 := fun j hj => hx₃.1 j (by simp [U, hj])
  have hxnn : ∀ i, 0 ≤ x i := fun i => by
    rw [hxval]
    exact add_nonneg (mul_nonneg (by linarith) (hx₁nn i)) (mul_nonneg hr0.le (hx₃.2.1 i))
  have hxsum : ∑ i, x i = 1 := by
    simp only [hxval, Finset.sum_add_distrib, ← Finset.mul_sum, hx₁sum, hx₃.2.2]
    ring
  refine ⟨x, ⟨hX x₁ hx₁.1 x (fun j hj => by rw [hxval, hj, hx₃0 j hj]; ring) hxnn hxsum,
    fun ψ => ?_⟩, hPx⟩
  have hψ := hx₁.2 ψ
  rcases hcases ψ.1 ψ.2 with ⟨i, hi⟩ | hi | ⟨φ, hφ, hi⟩
  · rw [hi] at hψ ⊢
    refine strict_transfer (fun h => ?_) (fun h => ?_) (fun h => ?_) hψ
    · simp only [coordF_apply] at h ⊢
      rw [hxval, h, hx₃0 i h]; ring
    · simp only [coordF_apply] at h ⊢
      rw [hxval]
      exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h) (mul_nonneg hr0.le (hx₃.2.1 i))
    · exact absurd (hx₁nn i) (not_le.mpr h)
  · rw [hi] at hψ ⊢
    refine strict_transfer (fun _ => ?_) (fun h => ?_) (fun h => ?_) hψ
    · simp [hxsum]
    · simp [hx₁sum] at h
    · simp [hx₁sum] at h
  · have hty := hy.2 ⟨φ, hφ⟩
    have hsψ : s ψ = t ⟨φ, hφ⟩ := by
      simp only [t]
      congr 1
      exact Subtype.ext hi
    rw [hsψ, hi]
    change StrictSignCond (t ⟨φ, hφ⟩) φ (P x)
    rw [hPx]
    exact hty
private lemma exists_affineMap_of_affineIndependent {n m : ℕ}
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ι → EuclideanSpace ℝ (Fin m)} (hp : AffineIndependent ℝ p)
    (q : ι → EuclideanSpace ℝ (Fin n)) :
    ∃ B : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ i, B (p i) = q i := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  let v : {i : ι // i ≠ i₀} → EuclideanSpace ℝ (Fin m) := fun i => p i.1 -ᵥ p i₀
  have hli : LinearIndependent ℝ v :=
    (affineIndependent_iff_linearIndependent_vsub ℝ p i₀).mp hp
  let b := Module.Basis.span hli
  let L₀ : Submodule.span ℝ (Set.range v) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    b.constr ℝ (fun i => q i.1 -ᵥ q i₀)
  obtain ⟨L, hL⟩ := LinearMap.exists_extend L₀
  refine ⟨⟨fun y => L (y - p i₀) + q i₀, L, fun x y => by
    simp only [vadd_eq_add, map_add, add_sub_assoc]
    abel⟩, fun i => ?_⟩
  by_cases hi : i = i₀
  · subst hi
    simp
  · have hmem : p i -ᵥ p i₀ ∈ Submodule.span ℝ (Set.range v) :=
      Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    have hL_eq : L (p i - p i₀) = L₀ ⟨p i -ᵥ p i₀, hmem⟩ :=
      LinearMap.congr_fun hL ⟨p i -ᵥ p i₀, hmem⟩
    have hb_eq : (⟨p i -ᵥ p i₀, hmem⟩ : Submodule.span ℝ (Set.range v)) = b ⟨i, hi⟩ := by
      ext
      simp [b, Module.Basis.span_apply, v]
    dsimp only [AffineMap.coe_mk]
    rw [hL_eq, hb_eq, Module.Basis.constr_basis]
    simp [vsub_eq_sub]


private lemma polyhedron_isCompact {n : ℕ} (K : EuclideanComplex n) (hK : K.IsFinite) :
    IsCompact K.polyhedron :=
  hK.isCompact_biUnion fun σ _ => by
    unfold Simplex.carrier; exact σ.vertices.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

private lemma carrier_subset_polyhedron {n : ℕ} (K : EuclideanComplex n) {σ : Simplex n}
    (hσ : σ ∈ K.simplices) : σ.carrier ⊆ K.polyhedron := fun _ hx =>
  Set.mem_biUnion hσ hx

private lemma isFinite_of_isSubdivision {n : ℕ} {K' K : EuclideanComplex n}
    (hK : K.IsFinite) (h : K'.IsSubdivision K) : K'.IsFinite := by
  have hcpt : IsCompact K.polyhedron := polyhedron_isCompact K hK
  have hfin := K'.locallyFinite.finite_nonempty_inter_compact hcpt
  have huniv : {i : K'.simplices | (i.1.carrier ∩ K.polyhedron).Nonempty} = Set.univ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨v, hv⟩ := i.1.nonempty
    have hvc : v ∈ i.1.carrier := subset_convexHull ℝ _ hv
    refine ⟨v, hvc, ?_⟩
    rw [← h.1]
    exact carrier_subset_polyhedron K' i.2 hvc
  rw [huniv] at hfin
  have : Finite K'.simplices := Set.finite_univ_iff.mp hfin
  exact Set.toFinite _

/-- A closed cell of a nonempty open cell of `|K|`, for functionals cutting out the
simplices of `K`, lies in a simplex of `K`. -/
private lemma closedCell_subset_simplex {n : ℕ} (K : EuclideanComplex n)
    (Φ : Finset (Functional n))
    (hcut : ∀ σ ∈ K.simplices, ∃ Φ_eq Φ_ge, Φ_eq ⊆ Φ ∧ Φ_ge ⊆ Φ ∧
      ∀ x, x ∈ σ.carrier ↔ (∀ φ ∈ Φ_eq, φ x = 0) ∧ (∀ φ ∈ Φ_ge, 0 ≤ φ x))
    (s : Φ → Fin 3) (hne : (OpenCell K.polyhedron Φ s).Nonempty) :
    ∃ σ ∈ K.simplices, ClosedCell Φ s ⊆ σ.carrier := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨σ, hσ, hxσ⟩ := Set.mem_iUnion₂.mp hx₀.1
  obtain ⟨Φ_eq, Φ_ge, heq, hge, hσcut⟩ := hcut σ hσ
  have h₀ := (hσcut x₀).mp hxσ
  refine ⟨σ, hσ, fun x hx => (hσcut x).mpr ⟨fun φ hφ => ?_, fun φ hφ => ?_⟩⟩
  · let i : Φ := ⟨φ, heq hφ⟩
    have hi := (strict_zero_iff (hx₀.2 i)).mp (h₀.1 φ hφ)
    simpa [hi, ClosedSignCond, i] using hx i
  · let i : Φ := ⟨φ, hge hφ⟩
    have hi := hx₀.2 i
    have hxi := hx i
    have hn : 0 ≤ i.1 x₀ := h₀.2 φ hφ
    change 0 ≤ i.1 x
    generalize s i = a at hi hxi
    fin_cases a
    · simp only [ClosedSignCond] at hxi; exact le_of_eq hxi.symm
    · simpa only [ClosedSignCond] using hxi
    · simp only [StrictSignCond] at hi; exact absurd hn (not_le.mpr hi)

private lemma supp_isBounded {N : ℕ} (U : Finset (Fin N)) : Bornology.IsBounded (Supp U) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun z hz => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_one.mpr
  calc ∑ i, ‖z i‖ ^ 2 ≤ ∑ i, z i := by
        apply Finset.sum_le_sum
        intro i _
        have h0 := hz.2.1 i
        have h1 : z i ≤ 1 := hz.2.2 ▸ Finset.single_le_sum (fun j _ => hz.2.1 j)
          (Finset.mem_univ i)
        rw [Real.norm_eq_abs, abs_of_nonneg h0, sq]
        nlinarith
    _ = 1 := hz.2.2

/-- Two affine maps agreeing on a set agree on its convex hull. -/
private lemma affine_eqOn_convexHull {n m : ℕ} (f g : Ambient n →ᵃ[ℝ] Ambient m)
    (s : Set (Ambient n)) (h : ∀ x ∈ s, f x = g x) : ∀ x ∈ convexHull ℝ s, f x = g x := by
  have hc : Convex ℝ {x | f x = g x} := by
    have : {x | f x = g x} = (f - g) ⁻¹' {0} := by
      ext x; simp [sub_eq_zero]
    rw [this]
    exact (convex_singleton 0).affine_preimage _
  exact fun x hx => convexHull_min h hc hx

/-- `Q` keeps the vertices of a simplex lying in a piece `Supp (idx σ)` affinely
independent. -/
private lemma stdQ_affineIndep {N n : ℕ} (vt : Fin N → Ambient n) (hinj : Function.Injective vt)
    (σ : Simplex n) (ρ : Simplex N) (hρ : ρ.carrier ⊆ Supp (idx vt σ)) :
    AffineIndependent ℝ (fun v : ρ.vertices => stdQ vt v) := by
  classical
  intro s w hw hvs
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hvs
  let d : Ambient N := ∑ i ∈ s, w i • (i : Ambient N)
  have hmem (v : ρ.vertices) : (v : Ambient N) ∈ Supp (idx vt σ) :=
    hρ (subset_convexHull ℝ _ v.2)
  have hd : d = 0 := by
    apply eq_zero_of_stdQ vt (idx vt σ) (idx_affineIndep vt hinj σ) d
    · intro j hj
      simp [d, (hmem _).1 j hj]
    · simp only [d, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, (hmem _).2.2, mul_one, hw]
    · simp only [d, map_sum, map_smul]
      exact hvs
  have hρvs : s.weightedVSub (fun v : ρ.vertices => (v : Ambient N)) w = 0 := by
    rw [Finset.weightedVSub_eq_linear_combination _ hw]
    exact hd
  exact ρ.affineIndep s w hw hρvs

theorem solution {n m : ℕ}
    (K₁ : EuclideanComplex n) (K₂ : EuclideanComplex m)
    (h₁ : K₁.IsFinite) (h₂ : K₂.IsFinite)
    (h : K₁.polyhedron → K₂.polyhedron) (hc : Continuous h)
    (L : EuclideanComplex n) (hL : L.IsSubdivision K₁)
    (haff : ∀ ρ ∈ L.simplices, ∃ A : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m),
      ∀ x : K₁.polyhedron, x.1 ∈ ρ.carrier → (h x : EuclideanSpace ℝ (Fin m)) = A x.1) :
    IsPLMap K₁ K₂ h := by
  classical
  have hLfin : L.IsFinite := isFinite_of_isSubdivision h₁ hL
  ------------------------------------------------------------------
  -- vertex enumeration and the maps `Q`, `P`
  ------------------------------------------------------------------
  let Vfs : Finset (Ambient n) := hLfin.toFinset.biUnion (fun σ => σ.vertices)
  let N := Vfs.card
  let vt : Fin N → Ambient n := fun i => (Vfs.equivFin.symm i).1
  have hinj : Function.Injective vt := fun i j hij =>
    Vfs.equivFin.symm.injective (Subtype.ext hij)
  have hcov : ∀ σ ∈ L.simplices, ∀ v ∈ σ.vertices, ∃ i, vt i = v := by
    intro σ hσ v hv
    have hvV : v ∈ Vfs := Finset.mem_biUnion.mpr ⟨σ, hLfin.mem_toFinset.mpr hσ, hv⟩
    exact ⟨Vfs.equivFin ⟨v, hvV⟩, by simp [vt]⟩
  let H : Ambient n → Ambient m := fun x =>
    if hx : x ∈ K₁.polyhedron then (h ⟨x, hx⟩).1 else 0
  have hH (x : K₁.polyhedron) : H x.1 = (h x).1 := by simp [H, dif_pos x.2]
  have hHK₂ (x : Ambient n) (hx : x ∈ K₁.polyhedron) : H x ∈ K₂.polyhedron := by
    simp only [H, dif_pos hx]; exact (h ⟨x, hx⟩).2
  have hLK₁ : ∀ {σ : Simplex n}, σ ∈ L.simplices → σ.carrier ⊆ K₁.polyhedron :=
    fun hσ => hL.1 ▸ carrier_subset_polyhedron L hσ
  choose! A hA using haff
  have hHA : ∀ σ ∈ L.simplices, ∀ x ∈ σ.carrier, H x = A σ x := fun σ hσ x hx => by
    rw [hH ⟨x, hLK₁ hσ hx⟩]
    exact hA σ hσ ⟨x, hLK₁ hσ hx⟩ hx
  let hv : Fin N → Ambient m := fun i => H (vt i)
  let Q := stdQ vt
  let P := stdQ hv
  let X : Set (Ambient N) := {z | ∃ σ ∈ L.simplices, z ∈ Supp (idx vt σ)}
  have hXsupp : ∀ x ∈ X, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := by
    rintro x ⟨σ, _, hx⟩
    exact ⟨hx.2.1, hx.2.2⟩
  have hHQ : ∀ σ ∈ L.simplices, ∀ z ∈ Supp (idx vt σ), H (Q z) = P z := by
    intro σ hσ z hz
    rw [hHA σ hσ _ (stdQ_mem_carrier vt σ hz), affine_stdQ vt (A σ) z hz.2.2]
    simp only [stdQ_apply, P, hv]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ idx vt σ
    · rw [hHA σ hσ (vt i) (subset_convexHull ℝ _ (Finset.mem_filter.mp hi).2)]
    · simp [hz.1 i hi]
  have hQX : Q '' X = K₁.polyhedron := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z, ⟨σ, hσ, hz⟩, rfl⟩
      exact hLK₁ hσ (stdQ_mem_carrier vt σ hz)
    · intro x hx
      rw [← hL.1] at hx
      obtain ⟨σ, hσ, hxσ⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨z, hz, hzx⟩ := exists_supp_of_mem_carrier vt hinj σ (hcov σ hσ) hxσ
      exact ⟨z, ⟨σ, hσ, hz⟩, hzx⟩
  have hQinj : Set.InjOn Q X := by
    rintro z ⟨σ, hσ, hz⟩ z' ⟨σ', hσ', hz'⟩ heq
    exact stdQ_injOn vt hinj L hcov hσ hσ' hz hz' heq
  ------------------------------------------------------------------
  -- target functionals and the target subdivision `K₂'`
  ------------------------------------------------------------------
  let TS : Set (Simplex m) := {σ | (σ.vertices : Set (Ambient m)) ⊆ Set.range hv}
  have hTS : TS.Finite := by
    apply Set.Finite.of_finite_image (f := fun σ : Simplex m => σ.vertices)
    · apply ((Finset.univ.image hv).powerset : Set (Finset (Ambient m))).toFinite.subset
      rintro _ ⟨σ, hσ, rfl⟩
      simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
        Finset.coe_subset]
      intro v hv'
      obtain ⟨i, rfl⟩ := hσ hv'
      exact Finset.mem_image_of_mem hv (Finset.mem_univ i)
    · exact fun σ _ τ _ hστ => simplex_eq_of_vertices hστ
  obtain ⟨Φ_T, hΦ_T⟩ := exists_defining_functionals (h₂.toFinset ∪ hTS.toFinset)
  have hcutK₂ : ∀ σ ∈ K₂.simplices, ∃ Φ_eq Φ_ge, Φ_eq ⊆ Φ_T ∧ Φ_ge ⊆ Φ_T ∧
      ∀ x, x ∈ σ.carrier ↔ (∀ φ ∈ Φ_eq, φ x = 0) ∧ (∀ φ ∈ Φ_ge, 0 ≤ φ x) :=
    fun σ hσ => hΦ_T σ (Finset.mem_union_left _ (h₂.mem_toFinset.mpr hσ))
  have hcara : ∀ σ : Simplex m, (σ.vertices : Set (Ambient m)) ⊆ Set.range hv →
      ∃ Φ_eq Φ_ge, Φ_eq ⊆ Φ_T ∧ Φ_ge ⊆ Φ_T ∧
        ∀ x, x ∈ σ.carrier ↔ (∀ φ ∈ Φ_eq, φ x = 0) ∧ (∀ φ ∈ Φ_ge, 0 ≤ φ x) :=
    fun σ hσ => hΦ_T σ (Finset.mem_union_right _ (hTS.mem_toFinset.mpr hσ))
  let Y := K₂.polyhedron
  have hsubT : ∀ t, (OpenCell Y Φ_T t).Nonempty → ∃ σ ∈ K₂.simplices, ClosedCell Φ_T t ⊆ σ.carrier :=
    fun t ht => closedCell_subset_simplex K₂ Φ_T hcutK₂ t ht
  let b' : (Φ_T → Fin 3) → Ambient m := fun t =>
    if hne : (OpenCell Y Φ_T t).Nonempty then hne.choose else 0
  have hb' : ∀ t, (OpenCell Y Φ_T t).Nonempty → b' t ∈ OpenCell Y Φ_T t := fun t hne => by
    simpa [b', dif_pos hne] using hne.choose_spec
  obtain ⟨K₂', _, hK₂'poly, hK₂'ch, hK₂'mk⟩ := exists_chainComplex Y Φ_T b' hb'
    (fun t ht => by
      obtain ⟨σ, hσ, hsub⟩ := hsubT t ht
      exact hsub.trans (carrier_subset_polyhedron K₂ hσ))
    (fun t ht => by
      obtain ⟨σ, _, hsub⟩ := hsubT t ht
      exact ((σ.vertices.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded).subset hsub)
  have hK₂' : K₂'.IsSubdivision K₂ := by
    refine ⟨hK₂'poly, fun σ hσ => ?_⟩
    obtain ⟨Γ, hΓ, hσv⟩ := hK₂'ch σ hσ
    obtain ⟨t, ht, hsub⟩ := chain_carrier_subset hb' hΓ
    obtain ⟨τ, hτ, hτsub⟩ := hsubT t (hΓ.2.1 t ht)
    refine ⟨τ, hτ, ?_⟩
    rw [Simplex.carrier, hσv]
    exact hsub.trans hτsub
  ------------------------------------------------------------------
  -- domain functionals and the domain subdivision `M`
  ------------------------------------------------------------------
  let Φ_D : Finset (Functional N) := (Finset.univ.image coordF) ∪
    ({sumF} ∪ Φ_T.image (fun φ => φ.comp P.toAffineMap))
  have hmemD : ∀ φ ∈ Φ_T, φ.comp P.toAffineMap ∈ Φ_D := fun φ hφ =>
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hφ))
  have hcoordD : ∀ i, coordF i ∈ Φ_D := fun i =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hsumD : (sumF : Functional N) ∈ Φ_D :=
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
  have hcases : ∀ ψ ∈ Φ_D, (∃ i, ψ = coordF i) ∨ ψ = sumF ∨
      ∃ φ ∈ Φ_T, ψ = φ.comp P.toAffineMap := by
    intro ψ hψ
    rcases Finset.mem_union.mp hψ with h' | h'
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h'
      exact Or.inl ⟨i, rfl⟩
    · rcases Finset.mem_union.mp h' with h'' | h''
      · exact Or.inr (Or.inl (Finset.mem_singleton.mp h''))
      · obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp h''
        exact Or.inr (Or.inr ⟨φ, hφ, rfl⟩)
  have hX : ∀ x₁ ∈ X, ∀ x : Ambient N, (∀ j, x₁ j = 0 → x j = 0) → (∀ i, 0 ≤ x i) →
      ∑ i, x i = 1 → x ∈ X := by
    rintro x₁ ⟨σ, hσ, hx₁⟩ x hsupp hnn hsum
    exact ⟨σ, hσ, fun j hj => hsupp j (hx₁.1 j hj), hnn, hsum⟩
  let tmap : (Φ_D → Fin 3) → (Φ_T → Fin 3) := fun s φ => s ⟨_, hmemD φ.1 φ.2⟩
  have htne : ∀ s, (OpenCell X Φ_D s).Nonempty → (OpenCell Y Φ_T (tmap s)).Nonempty := by
    rintro s ⟨x₁, hx₁⟩
    obtain ⟨σ, hσ, hx₁σ⟩ := hx₁.1
    refine ⟨P x₁, ?_, fun φ => hx₁.2 ⟨_, hmemD φ.1 φ.2⟩⟩
    rw [← hHQ σ hσ x₁ hx₁σ]
    exact hHK₂ _ (hLK₁ hσ (stdQ_mem_carrier vt σ hx₁σ))
  have hlift : ∀ s, (OpenCell X Φ_D s).Nonempty →
      ∃ x ∈ OpenCell X Φ_D s, P x = b' (tmap s) := fun s hs =>
    exists_preimage_in_cell hv Φ_T Φ_D X Y hcara hmemD hcases hX hXsupp s hs.choose_spec
      (hb' (tmap s) (htne s hs))
  let b : (Φ_D → Fin 3) → Ambient N := fun s =>
    if hs : (OpenCell X Φ_D s).Nonempty then (hlift s hs).choose else 0
  have hb : ∀ s, (OpenCell X Φ_D s).Nonempty → b s ∈ OpenCell X Φ_D s := fun s hs => by
    simp only [b, dif_pos hs]; exact (hlift s hs).choose_spec.1
  have hPb : ∀ s, (OpenCell X Φ_D s).Nonempty → P (b s) = b' (tmap s) := fun s hs => by
    simp only [b, dif_pos hs]; exact (hlift s hs).choose_spec.2
  -- closed domain cells lie in a piece `Supp (idx σ)`
  have hsubD : ∀ s, (OpenCell X Φ_D s).Nonempty →
      ∃ σ ∈ L.simplices, ClosedCell Φ_D s ⊆ Supp (idx vt σ) := by
    rintro s ⟨x₁, hx₁⟩
    obtain ⟨σ, hσ, hx₁σ⟩ := hx₁.1
    refine ⟨σ, hσ, fun z hz => ⟨fun j hj => ?_, fun i => ?_, ?_⟩⟩
    · have h1 := hx₁.2 ⟨coordF j, hcoordD j⟩
      have h2 := hz ⟨coordF j, hcoordD j⟩
      have hs0 := (strict_zero_iff h1).mp (by simpa using hx₁σ.1 j hj)
      rw [hs0] at h2
      simpa [ClosedSignCond] using h2
    · have h1 := hx₁.2 ⟨coordF i, hcoordD i⟩
      have h2 := hz ⟨coordF i, hcoordD i⟩
      have hn : 0 ≤ x₁ i := hx₁σ.2.1 i
      generalize s ⟨coordF i, hcoordD i⟩ = a at h1 h2
      fin_cases a
      · simp only [ClosedSignCond, coordF_apply] at h2; exact le_of_eq h2.symm
      · simpa only [ClosedSignCond, coordF_apply] using h2
      · simp only [StrictSignCond, coordF_apply] at h1; exact absurd hn (not_le.mpr h1)
    · have h1 := hx₁.2 ⟨sumF, hsumD⟩
      have h2 := hz ⟨sumF, hsumD⟩
      have hs0 := (strict_zero_iff h1).mp (by simp [hx₁σ.2.2])
      rw [hs0] at h2
      simp only [ClosedSignCond, sumF_apply] at h2
      linarith
  obtain ⟨M, _, hMpoly, hMch, hMmk⟩ := exists_chainComplex X Φ_D b hb
    (fun s hs => by
      obtain ⟨σ, hσ, hsub⟩ := hsubD s hs
      exact fun z hz => ⟨σ, hσ, hsub hz⟩)
    (fun s hs => by
      obtain ⟨σ, _, hsub⟩ := hsubD s hs
      exact (supp_isBounded _).subset hsub)
  have hMpiece : ∀ ρ ∈ M.simplices, ∃ σ ∈ L.simplices, ρ.carrier ⊆ Supp (idx vt σ) := by
    intro ρ hρ
    obtain ⟨Γ, hΓ, hρv⟩ := hMch ρ hρ
    obtain ⟨s, hs, hsub⟩ := chain_carrier_subset hb hΓ
    obtain ⟨σ, hσ, hσsub⟩ := hsubD s (hΓ.2.1 s hs)
    refine ⟨σ, hσ, ?_⟩
    rw [Simplex.carrier, hρv]
    exact hsub.trans hσsub
  have hMX : ∀ ρ ∈ M.simplices, ρ.carrier ⊆ X := fun ρ hρ => by
    rw [← hMpoly]; exact carrier_subset_polyhedron M hρ
  ------------------------------------------------------------------
  -- transport `M` to `ℝⁿ` along `Q`
  ------------------------------------------------------------------
  have hAI : ∀ ρ ∈ M.simplices, AffineIndependent ℝ (fun v : ρ.vertices => Q v) := by
    intro ρ hρ
    obtain ⟨σ, _, hsub⟩ := hMpiece ρ hρ
    exact stdQ_affineIndep vt hinj σ ρ hsub
  have hQinjV : ∀ ρ ∈ M.simplices, Set.InjOn Q ρ.vertices := fun ρ hρ =>
    hQinj.mono (fun v hv' => hMX ρ hρ (subset_convexHull ℝ _ hv'))
  have hAIimg : ∀ ρ ∈ M.simplices,
      AffineIndependent ℝ (fun v : ρ.vertices.image Q => (v : Ambient n)) := by
    intro ρ hρ
    have h1 := (hAI ρ hρ).range
    let e : (ρ.vertices.image Q) ↪ Set.range (fun v : ρ.vertices => Q v) :=
      ⟨fun v => ⟨v.1, by
        obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp v.2
        exact ⟨⟨w, hw⟩, hwv⟩⟩, fun v w hvw => by
          simp only [Subtype.mk.injEq] at hvw; exact Subtype.ext hvw⟩
    exact h1.comp_embedding e
  let mkQ : {ρ // ρ ∈ M.simplices} → Simplex n := fun ρ =>
    ⟨ρ.1.vertices.image Q, ρ.1.nonempty.image Q, hAIimg ρ.1 ρ.2⟩
  have hcarQ : ∀ ρ : {ρ // ρ ∈ M.simplices}, (mkQ ρ).carrier = Q '' ρ.1.carrier := by
    intro ρ
    simp only [Simplex.carrier, mkQ, Finset.coe_image]
    exact (Q.toAffineMap.image_convexHull _).symm
  let S1 : Set (Simplex n) := Set.range mkQ
  have hMfin' : Finite {ρ // ρ ∈ M.simplices} := by
    have := isFinite_of_isSubdivision (K := M) (K' := M) (by assumption) ⟨rfl, fun σ hσ => ⟨σ, hσ, le_rfl⟩⟩
    exact this.to_subtype
  have hS1fin : S1.Finite := Set.finite_range _
  let : Finite S1 := hS1fin
  let K₁' : EuclideanComplex n := {
    simplices := S1
    locallyFinite := locallyFinite_of_finite _
    face_closed := by
      rintro σ τ ⟨ρ, rfl⟩ hface
      let vs := ρ.1.vertices.filter (fun v => Q v ∈ τ.vertices)
      have him : vs.image Q = τ.vertices := by
        ext v
        constructor
        · intro hv'
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv'
          exact (Finset.mem_filter.mp hw).2
        · intro hv'
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (hface hv')
          exact Finset.mem_image_of_mem Q (Finset.mem_filter.mpr ⟨hw, hv'⟩)
      have hvsne : vs.Nonempty := Finset.Nonempty.of_image (him ▸ τ.nonempty)
      let fe : vs ↪ ρ.1.vertices :=
        ⟨fun v => ⟨v.1, (Finset.mem_filter.mp v.2).1⟩,
          fun v w hvw => by
          simp only [Subtype.mk.injEq] at hvw; exact Subtype.ext hvw⟩
      let ρ' : Simplex N := ⟨vs, hvsne, ρ.1.affineIndep.comp_embedding fe⟩
      have hρ' : ρ' ∈ M.simplices := M.face_closed ρ.2 (Finset.filter_subset _ _)
      exact ⟨⟨ρ', hρ'⟩, simplex_eq_of_vertices him⟩
    inter_face := by
      rintro σ₁ σ₂ ⟨ρ₁, rfl⟩ ⟨ρ₂, rfl⟩ hne
      rw [hcarQ, hcarQ] at hne ⊢
      obtain ⟨x, ⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, hz₂e⟩⟩ := hne
      have hz : z₂ = z₁ := hQinj (hMX _ ρ₂.2 hz₂) (hMX _ ρ₁.2 hz₁) hz₂e
      subst hz
      obtain ⟨ρ₃, hρ₃, h31, h32, h3car⟩ := M.inter_face ρ₁.2 ρ₂.2 ⟨z₂, hz₁, hz₂⟩
      refine ⟨mkQ ⟨ρ₃, hρ₃⟩, ⟨⟨ρ₃, hρ₃⟩, rfl⟩, Finset.image_subset_image h31,
        Finset.image_subset_image h32, ?_⟩
      rw [hcarQ, h3car]
      apply Set.Subset.antisymm (Set.image_inter_subset _ _ _)
      rintro _ ⟨⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, hw₂e⟩⟩
      have hw : w₂ = w₁ := hQinj (hMX _ ρ₂.2 hw₂) (hMX _ ρ₁.2 hw₁) hw₂e
      subst hw
      exact ⟨w₂, ⟨hw₁, hw₂⟩, rfl⟩ }
  have hK₁'poly : K₁'.polyhedron = K₁.polyhedron := by
    rw [← hQX, ← hMpoly]
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨σ, ⟨ρ, rfl⟩, hxσ⟩ := Set.mem_iUnion₂.mp hx
      rw [hcarQ] at hxσ
      obtain ⟨z, hz, rfl⟩ := hxσ
      exact ⟨z, carrier_subset_polyhedron M ρ.2 hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨ρ, hρ, hzρ⟩ := Set.mem_iUnion₂.mp hz
      refine Set.mem_iUnion₂.mpr ⟨mkQ ⟨ρ, hρ⟩, ⟨⟨ρ, hρ⟩, rfl⟩, ?_⟩
      rw [hcarQ]
      exact ⟨z, hzρ, rfl⟩
  have hK₁' : K₁'.IsSubdivision K₁ := by
    refine ⟨hK₁'poly, ?_⟩
    rintro _ ⟨ρ, rfl⟩
    obtain ⟨σ, hσ, hsub⟩ := hMpiece ρ.1 ρ.2
    obtain ⟨κ, hκ, hσκ⟩ := hL.2 σ hσ
    refine ⟨κ, hκ, ?_⟩
    rw [hcarQ]
    rintro _ ⟨z, hz, rfl⟩
    exact hσκ (stdQ_mem_carrier vt σ (hsub hz))
  ------------------------------------------------------------------
  -- `h` is simplicial from `K₁'` to `K₂'`
  ------------------------------------------------------------------
  refine ⟨hc, K₁', K₂', hK₁', hK₂', ?_⟩
  rintro _ ⟨ρ, rfl⟩
  obtain ⟨Γ, hΓ, hρv⟩ := hMch ρ.1 ρ.2
  have hΓ' : CellChain Y Φ_T (Γ.image tmap) := by
    refine ⟨hΓ.1.image _, ?_, ?_⟩
    · intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      exact htne s (hΓ.2.1 s hs)
    · intro t₁ ht₁ t₂ ht₂
      obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp ht₁
      obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp ht₂
      rcases hΓ.2.2 s₁ hs₁ s₂ hs₂ with h12 | h21
      · exact Or.inl fun φ => h12 _
      · exact Or.inr fun φ => h21 _
  obtain ⟨τ, hτ, hτv⟩ := hK₂'mk _ hΓ'
  have hne : Nonempty ρ.1.vertices := ρ.1.nonempty.to_subtype
  obtain ⟨A', hA'⟩ := exists_affineMap_of_affineIndependent (n := m) (hAI ρ.1 ρ.2)
    (fun v : ρ.1.vertices => P v)
  have hagree : ∀ z ∈ ρ.1.carrier, A' (Q z) = P z := by
    have := affine_eqOn_convexHull (A'.comp Q.toAffineMap) P.toAffineMap
      (ρ.1.vertices : Set (Ambient N)) (fun v hv' => by
        simpa using hA' ⟨v, hv'⟩)
    exact fun z hz => by simpa using this z hz
  refine ⟨τ, hτ, A', ?_, ?_⟩
  · intro w hw
    obtain ⟨v, hv', rfl⟩ := Finset.mem_image.mp hw
    rw [hagree v (subset_convexHull ℝ _ hv'), hτv]
    rw [hρv] at hv'
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv'
    rw [hPb s (hΓ.2.1 s hs)]
    exact Finset.mem_image_of_mem b' (Finset.mem_image_of_mem tmap hs)
  · intro x hx
    rw [hcarQ] at hx
    obtain ⟨z, hz, hzx⟩ := hx
    obtain ⟨σ, hσ, hsub⟩ := hMpiece ρ.1 ρ.2
    change (h ⟨x.1, _⟩).1 = A' x.1
    rw [← hH ⟨x.1, _⟩, ← hzx, hagree z hz, hHQ σ hσ z (hsub hz)]
