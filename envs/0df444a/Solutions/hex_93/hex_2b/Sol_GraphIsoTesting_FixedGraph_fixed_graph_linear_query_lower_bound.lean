-- Prove2me | solution 1 for GraphIsoTesting.FixedGraph.fixed_graph_linear_query_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:29:25.348666+00:00
-- url     : https://prove2.me/submissions/1b6304a8-1b41-4fa1-841c-7b708ca54f6d

import Mathlib
import Definitions.hex_53.hex_f6.Def_GraphIsoTesting_FixedGraph_ParityGadget
import Theorems.hex_b2.hex_0f.Thm_GraphIsoTesting_FixedGraph_hard_sparse_system
import Theorems.hex_30.hex_f1.Thm_GraphIsoTesting_FixedGraph_image_membership_lower_bound
import Theorems.hex_cd.hex_42.Thm_GraphIsoTesting_FixedGraph_gadget_completeness
import Theorems.hex_21.hex_4c.Thm_GraphIsoTesting_FixedGraph_one_bit_emulation
import Theorems.hex_44.hex_6f.Thm_GraphIsoTesting_FixedGraph_distance_transfer
import Theorems.hex_e1.hex_ba.Thm_GraphIsoTesting_FixedGraph_gadgetOracle_valid
import Theorems.hex_41.hex_27.Thm_GraphIsoTesting_FixedGraph_exists_perm_respecting_classes
import Theorems.hex_ab.hex_5c.Thm_GraphIsoTesting_FixedGraph_edgeMismatch_le_of_eqOn

namespace GraphIsoTesting.FixedGraph

open Classical


/-- Simulating a tree by translating every query into one query of another oracle. -/
def M130simTree {Q R Q' R' : Type} (coord : Q → Q') (ans : Q → R' → R) :
    (q : ℕ) → QueryTree Q R q → QueryTree Q' R' q
  | 0, t => t
  | _ + 1, .inl o => .inl o
  | q + 1, .inr (x, next) => .inr (coord x, fun r' => M130simTree coord ans q (next (ans x r')))

theorem M130sim_execute {Q R Q' R' : Type} (coord : Q → Q') (ans : Q → R' → R) :
    ∀ (q : ℕ) (t : QueryTree Q R q) (b : Q' → R'),
      (execute q (M130simTree coord ans q t) b).2 = (execute q t (fun x => ans x (b (coord x)))).2
  | 0, t, b => rfl
  | q + 1, .inl o, b => rfl
  | q + 1, .inr (x, next), b => by
      simp only [M130simTree, execute]
      exact M130sim_execute coord ans q _ b

theorem M130sim_output {Q R Q' R' : Type} (coord : Q → Q') (ans : Q → R' → R) {q : ℕ}
    (T : RandomizedTester Q R q) (b : Q' → R') (out : Bool) :
    outputProbability (T.map (M130simTree coord ans q)) b out =
      outputProbability T (fun x => ans x (b (coord x))) out := by
  unfold outputProbability
  rw [PMF.map_comp]
  congr 2
  funext t
  exact M130sim_execute coord ans q t b

/-- A classical partial inverse of an embedding. -/
noncomputable def M130pre {V W : Type} (ι : V ↪ W) (x : W) : Option V :=
  if h : ∃ u, ι u = x then some h.choose else none

theorem M130pre_apply {V W : Type} (ι : V ↪ W) (u : V) : M130pre ι (ι u) = some u := by
  have h : ∃ u', ι u' = ι u := ⟨u, rfl⟩
  simp only [M130pre, dif_pos h]
  exact congrArg some (ι.injective h.choose_spec)

theorem M130pre_none {V W : Type} (ι : V ↪ W) (x : W) (hx : ∀ u, ι u ≠ x) :
    M130pre ι x = none := by
  have h : ¬ ∃ u, ι u = x := fun ⟨u, hu⟩ => hx u hu
  simp only [M130pre, dif_neg h]

/-- Transport of an incidence oracle along an embedding; outside the range there are no neighbors. -/
noncomputable def M130mapOracle {V W : Type} {d : ℕ} (ι : V ↪ W) (o : IncidenceOracle V d) :
    IncidenceOracle W d := fun x =>
  match M130pre ι x.1 with
  | some u => (o (u, x.2)).map ι
  | none => none

theorem M130valid_map {V W : Type} (G : SimpleGraph V) (d : ℕ) (o : IncidenceOracle V d)
    (ι : V ↪ W) (ho : ValidOracle G d o) :
    ValidOracle (G.map ι) d (M130mapOracle ι o) := by
  intro v
  by_cases hv : ∃ u, ι u = v
  · obtain ⟨u, rfl⟩ := hv
    obtain ⟨r, hr, h1, h2, h3⟩ := ho u
    refine ⟨r, hr, ?_, ?_, ?_⟩
    · intro p
      simp only [M130mapOracle, M130pre_apply]
      rw [← h1 p]
      cases o (u, p) <;> simp
    · intro w
      simp only [M130mapOracle, M130pre_apply, SimpleGraph.map_adj]
      constructor
      · rintro ⟨u', v', hadj, hu', rfl⟩
        have := ι.injective hu'; subst this
        obtain ⟨p, hp⟩ := (h2 v').1 hadj
        exact ⟨p, by rw [hp]; rfl⟩
      · rintro ⟨p, hp⟩
        cases hop : o (u, p) with
        | none => rw [hop] at hp; simp at hp
        | some v' =>
          rw [hop] at hp
          simp only [Option.map_some, Option.some.injEq] at hp
          exact ⟨u, v', (h2 v').2 ⟨p, hop⟩, rfl, hp⟩
    · intro p p' w hp hp'
      simp only [M130mapOracle, M130pre_apply] at hp hp'
      cases hop : o (u, p) with
      | none => rw [hop] at hp; simp at hp
      | some v' =>
        cases hop' : o (u, p') with
        | none => rw [hop'] at hp'; simp at hp'
        | some v'' =>
          rw [hop] at hp; rw [hop'] at hp'
          simp only [Option.map_some, Option.some.injEq] at hp hp'
          have : v' = v'' := ι.injective (hp.trans hp'.symm)
          subst this
          exact h3 p p' v' hop hop'
  · have hn : M130pre ι v = none := M130pre_none ι v (fun u hu => hv ⟨u, hu⟩)
    refine ⟨0, Nat.zero_le _, ?_, ?_, ?_⟩
    · intro p; simp [M130mapOracle, hn]
    · intro w
      simp only [M130mapOracle, hn, SimpleGraph.map_adj]
      constructor
      · rintro ⟨u', v', -, hu', -⟩; exact absurd ⟨u', hu'⟩ hv
      · rintro ⟨p, hp⟩; simp at hp
    · intro p p' w hp; simp [M130mapOracle, hn] at hp

theorem M130degree_of_valid {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ)
    (o : IncidenceOracle V d) (ho : ValidOracle G d o) : DegreeBound G d := by
  unfold DegreeBound
  intro v
  obtain ⟨r, -, -, h2, h3⟩ := ho v
  have key : ∀ u ∈ G.neighborFinset v, ∃ p : Fin d, o (v, p) = some u := fun u hu =>
    (h2 u).1 ((SimpleGraph.mem_neighborFinset _ _ _).1 hu)
  calc (G.neighborFinset v).card = ((G.neighborFinset v).map ⟨some, Option.some_injective _⟩).card :=
        (Finset.card_map _).symm
    _ ≤ (Finset.univ.image (fun p : Fin d => o (v, p))).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx
        obtain ⟨u, hu, rfl⟩ := hx
        obtain ⟨p, hp⟩ := key u hu
        exact Finset.mem_image.2 ⟨p, Finset.mem_univ _, hp⟩
    _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
    _ = d := by simp



theorem M130em_eq {V : Type} [Fintype V] (G H : SimpleGraph V) (π : Equiv.Perm V) :
    edgeMismatch G H π = (Finset.univ.filter fun e : Sym2 V =>
      ¬ (Sym2.map π.symm e ∈ G.edgeSet ↔ e ∈ H.edgeSet)).card := by
  unfold edgeMismatch
  apply congrArg Finset.card
  ext e
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, SimpleGraph.mem_edgeFinset,
    Finset.mem_filter, Finset.mem_univ, true_and]
  have key : (∃ a ∈ G.edgeSet, Sym2.map (⇑π) a = e) ↔ Sym2.map π.symm e ∈ G.edgeSet := by
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa [Sym2.map_map] using ha
    · intro h
      refine ⟨_, h, ?_⟩
      simp [Sym2.map_map]
  rw [key]
  tauto

theorem M130em_symm {V : Type} [Fintype V] (G H : SimpleGraph V) (σ : Equiv.Perm V) :
    edgeMismatch G H σ = edgeMismatch H G σ⁻¹ := by
  rw [M130em_eq, M130em_eq]
  refine Finset.card_bij (fun e _ => Sym2.map σ.symm e) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    have h1 : Sym2.map (σ⁻¹).symm (Sym2.map σ.symm e) = e := by
      simp [Sym2.map_map, Equiv.Perm.inv_def]
    rw [h1]; tauto
  · intro a _ b _ hab
    have := congrArg (Sym2.map σ) hab
    simpa [Sym2.map_map] using this
  · intro e he
    refine ⟨Sym2.map σ e, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      have h1 : Sym2.map (σ⁻¹).symm e = Sym2.map σ e := by
        congr 1
      have h2 : Sym2.map σ.symm (Sym2.map σ e) = e := by
        simp [Sym2.map_map]
      rw [h1] at he; rw [h2]; tauto
    · simp [Sym2.map_map]

theorem M130em_map {V W : Type} [Fintype V] [Fintype W] (G H : SimpleGraph V) (ι : V ↪ W)
    (μ : Equiv.Perm W) (σ : Equiv.Perm V) (hμ : ∀ u, μ (ι u) = ι (σ u)) :
    edgeMismatch (G.map ι) (H.map ι) μ = edgeMismatch G H σ := by
  have hμs : ∀ u, μ.symm (ι u) = ι (σ.symm u) := by
    intro u
    rw [Equiv.symm_apply_eq, hμ, Equiv.apply_symm_apply]
  have hrange : ∀ x : W, ∀ y : W, μ.symm x = y → (∃ u, ι u = y) → ∃ u, ι u = x := by
    rintro x y rfl ⟨u, hu⟩
    exact ⟨σ u, by rw [← hμ, hu, Equiv.apply_symm_apply]⟩
  rw [M130em_eq, M130em_eq]
  symm
  refine Finset.card_bij (fun e _ => Sym2.map ι e) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    have h1 : Sym2.map μ.symm (Sym2.map ι e) = Sym2.map ι (Sym2.map σ.symm e) := by
      simp only [Sym2.map_map]
      congr 1; funext x; exact hμs x
    rw [h1]
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.map_mk, SimpleGraph.mem_edgeSet, SimpleGraph.map_adj_apply] at he ⊢
      exact he
  · intro a _ b _ hab
    exact Sym2.map.injective ι.injective hab
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    induction e using Sym2.ind with
    | _ x y =>
      have he' := he
      simp only [Sym2.map_mk, SimpleGraph.mem_edgeSet, SimpleGraph.map_adj] at he'
      -- one of the two memberships holds, so x and y are in the range
      have hxy : (∃ u, ι u = x) ∧ (∃ u, ι u = y) := by
        by_cases hH : ∃ u' v', H.Adj u' v' ∧ ι u' = x ∧ ι v' = y
        · obtain ⟨u', v', -, h1, h2⟩ := hH; exact ⟨⟨u', h1⟩, ⟨v', h2⟩⟩
        · have hG : ∃ u' v', G.Adj u' v' ∧ ι u' = μ.symm x ∧ ι v' = μ.symm y := by
            by_contra hP; exact he' ⟨fun h => absurd h hP, fun h => absurd h hH⟩
          obtain ⟨u', v', -, h1, h2⟩ := hG
          exact ⟨hrange x _ rfl ⟨u', h1⟩, hrange y _ rfl ⟨v', h2⟩⟩
      obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hxy
      refine ⟨s(a, b), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.map_mk,
        SimpleGraph.mem_edgeSet]
      simp only [Sym2.map_mk, SimpleGraph.mem_edgeSet] at he
      rw [hμs, hμs, SimpleGraph.map_adj_apply, SimpleGraph.map_adj_apply] at he
      exact he

theorem M130iso_map {V W : Type} [Fintype V] [Fintype W] [DecidableEq W]
    (G H : SimpleGraph V) (ι : V ↪ W)
    (f : G ≃g H) : Nonempty (G.map ι ≃g H.map ι) := by
  let φ : Equiv.Perm W := Equiv.Perm.viaFintypeEmbedding (f.toEquiv : Equiv.Perm V) ι
  have hφ1 : ∀ u, φ (ι u) = ι (f u) := fun u =>
    Equiv.Perm.viaFintypeEmbedding_apply_image _ _ u
  have hφ2 : ∀ x, x ∉ Set.range ι → φ x = x := fun x hx =>
    Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hx
  refine ⟨⟨φ, ?_⟩⟩
  intro a b
  by_cases ha : a ∈ Set.range ι
  · by_cases hb : b ∈ Set.range ι
    · obtain ⟨u, rfl⟩ := ha; obtain ⟨v, rfl⟩ := hb
      show (H.map ι).Adj (φ (ι u)) (φ (ι v)) ↔ (G.map ι).Adj (ι u) (ι v)
      rw [hφ1, hφ1, SimpleGraph.map_adj_apply, SimpleGraph.map_adj_apply]
      exact f.map_adj_iff
    · show (H.map ι).Adj (φ a) (φ b) ↔ (G.map ι).Adj a b
      rw [hφ2 b hb]
      simp only [SimpleGraph.map_adj]
      constructor
      · rintro ⟨-, v', -, -, rfl⟩; exact absurd ⟨v', rfl⟩ hb
      · rintro ⟨-, v', -, -, rfl⟩; exact absurd ⟨v', rfl⟩ hb
  · show (H.map ι).Adj (φ a) (φ b) ↔ (G.map ι).Adj a b
    rw [hφ2 a ha]
    simp only [SimpleGraph.map_adj]
    constructor
    · rintro ⟨u', -, -, rfl, -⟩; exact absurd ⟨u', rfl⟩ ha
    · rintro ⟨u', -, -, rfl, -⟩; exact absurd ⟨u', rfl⟩ ha


theorem M130isoDist_eq {V : Type} [Fintype V] (G H : SimpleGraph V) :
    ∃ π, isoDistance G H = edgeMismatch G H π := by
  unfold isoDistance
  obtain ⟨π, -, hπ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (edgeMismatch G H)
  exact ⟨π, hπ⟩

section Core

variable {n m : ℕ} (A : BinaryMatrix m (m / 2)) (h : Sparse36 A)
  (ι : GadgetVertex m (m / 2) ↪ Fin n)

noncomputable def M130coord (j0 : Fin m) (x : Fin n × Fin 13) : Fin m :=
  match M130pre ι x.1 with
  | some u => (match queryCoordinate A h (u, x.2) with
      | some j => j
      | none => j0)
  | none => j0

noncomputable def M130ans (x : Fin n × Fin 13) (bit : Bit) : Option (Fin n) :=
  match M130pre ι x.1 with
  | some u => (match queryCoordinate A h (u, x.2) with
      | some _ => emulateAnswer A h (u, x.2) bit
      | none => emulateAnswer A h (u, x.2) 0).map ι
  | none => none

theorem M130oracle_eq (j0 : Fin m) (b : Fin m → Bit) :
    M130mapOracle ι (gadgetOracle A h b) =
      fun x => M130ans A h ι x (b (M130coord A h ι j0 x)) := by
  funext x
  unfold M130mapOracle M130ans M130coord
  cases hp : M130pre ι x.1 with
  | none => rfl
  | some u =>
    simp only
    rw [one_bit_emulation A h (u, x.2) b]
    cases queryCoordinate A h (u, x.2) <;> rfl

theorem M130range_card :
    (Finset.univ.filter fun v : Fin n => ¬ ∃ u, ι u = v).card =
      n - Fintype.card (GadgetVertex m (m / 2)) := by
  have h1 : (Finset.univ.filter fun v : Fin n => ∃ u, ι u = v) = Finset.univ.map ι := by
    ext v; simp
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun v : Fin n => ∃ u, ι u = v)
  rw [h1, Finset.card_map, Finset.card_univ, Finset.card_univ, Fintype.card_fin] at h2
  omega

theorem M130sound (K : ℕ) (hK : K = 2809)
    (hdt : ∀ (b : Fin m → Bit) (π : Equiv.Perm (GadgetVertex m (m / 2))),
      imageDistance A b ≤ K * gadgetMismatch A h b π)
    (hr : n - Fintype.card (GadgetVertex m (m / 2)) ≤ 12)
    (β : ℝ) (hβ : 0 < β) (hm : 1 ≤ m) (hmβ : 7100000 ≤ β * m)
    (hn : (n : ℝ) ≤ 13 / 2 * m + 13)
    (b : Fin m → Bit) (hfar : β * m < imageDistance A b) :
    β / (2809 * 169) * (n : ℝ) * (13 : ℕ) / 2 <
      (isoDistance ((gadgetGraph A h b).map ι) ((gadgetGraph A h 0).map ι) : ℝ) := by
  have hval : ValidOracle ((gadgetGraph A h b).map ι) 13 (M130mapOracle ι (gadgetOracle A h b)) :=
    M130valid_map _ _ _ ι (gadgetOracle_valid A h b)
  have hdeg := M130degree_of_valid _ _ _ hval
  obtain ⟨π, hπ⟩ := M130isoDist_eq ((gadgetGraph A h b).map ι) ((gadgetGraph A h 0).map ι)
  rw [hπ]
  let c : Fin n → Bool := fun v => decide (∃ u, ι u = v)
  obtain ⟨μ, hμ1, hμ2⟩ := exists_perm_respecting_classes c c (fun _ => rfl) π
  let S := Finset.univ.filter fun v => c (π v) ≠ c v
  have hS : ∀ v, v ∉ S → μ v = π v := by
    intro v hv
    apply hμ2
    simpa [S] using hv
  have hC1 := edgeMismatch_le_of_eqOn ((gadgetGraph A h b).map ι) ((gadgetGraph A h 0).map ι)
    13 hdeg π μ S hS
  -- the restriction σ of μ to the core
  have hrng : ∀ u, ∃ u', ι u' = μ (ι u) := by
    intro u
    have := hμ1 (ι u)
    simp only [c, decide_eq_decide] at this
    exact this.2 ⟨u, rfl⟩
  let f : GadgetVertex m (m / 2) → GadgetVertex m (m / 2) := fun u => (hrng u).choose
  have hf : ∀ u, ι (f u) = μ (ι u) := fun u => (hrng u).choose_spec
  have hfinj : Function.Injective f := by
    intro u v huv
    have := congrArg ι huv
    rw [hf, hf] at this
    exact ι.injective (μ.injective this)
  let σ : Equiv.Perm (GadgetVertex m (m / 2)) :=
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have hσ : ∀ u, μ (ι u) = ι (σ u) := fun u => (hf u).symm
  have hEM : edgeMismatch ((gadgetGraph A h b).map ι) ((gadgetGraph A h 0).map ι) μ =
      gadgetMismatch A h b σ⁻¹ := by
    rw [M130em_map _ _ ι μ σ hσ, M130em_symm]
    rfl
  have hdt' := hdt b σ⁻¹
  -- size of S
  have hScard : S.card ≤ 2 * 12 := by
    let R := Finset.univ.filter fun v : Fin n => ¬ ∃ u, ι u = v
    have hR : R.card ≤ 12 := by rw [M130range_card]; exact hr
    have hsub : S ⊆ R ∪ R.map π.symm.toEmbedding := by
      intro v hv
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, c, ne_eq,
        decide_eq_decide] at hv
      by_cases hvr : ∃ u, ι u = v
      · apply Finset.mem_union_right
        refine Finset.mem_map.2 ⟨π v, ?_, by simp⟩
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        intro h'; exact hv ⟨fun _ => hvr, fun _ => h'⟩
      · apply Finset.mem_union_left
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hvr
    calc S.card ≤ (R ∪ R.map π.symm.toEmbedding).card := Finset.card_le_card hsub
      _ ≤ R.card + (R.map π.symm.toEmbedding).card := Finset.card_union_le _ _
      _ ≤ 2 * 12 := by rw [Finset.card_map]; omega
  subst hK
  have key : (imageDistance A b : ℝ) ≤ 2809 * ((edgeMismatch ((gadgetGraph A h b).map ι)
      ((gadgetGraph A h 0).map ι) π : ℝ) + 624) := by
    have : imageDistance A b ≤ 2809 * (edgeMismatch ((gadgetGraph A h b).map ι)
        ((gadgetGraph A h 0).map ι) π + 624) := by
      calc imageDistance A b ≤ 2809 * gadgetMismatch A h b σ⁻¹ := hdt'
        _ = 2809 * edgeMismatch ((gadgetGraph A h b).map ι) ((gadgetGraph A h 0).map ι) μ := by
          rw [hEM]
        _ ≤ 2809 * (edgeMismatch ((gadgetGraph A h b).map ι)
            ((gadgetGraph A h 0).map ι) π + 624) := by
          apply Nat.mul_le_mul_left; omega
    exact_mod_cast this
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hβm : β ≤ β * m := by nlinarith
  have hβn : β * n ≤ β * (13 / 2 * m + 13) := mul_le_mul_of_nonneg_left hn hβ.le
  push_cast
  nlinarith

end Core


theorem M130core {n m : ℕ} (A : BinaryMatrix m (m / 2)) (h : Sparse36 A)
    (ι : GadgetVertex m (m / 2) ↪ Fin n) (j0 : Fin m) (K : ℕ) (hK : K = 2809)
    (hdt : ∀ (b : Fin m → Bit) (π : Equiv.Perm (GadgetVertex m (m / 2))),
      imageDistance A b ≤ K * gadgetMismatch A h b π)
    (hr : n - Fintype.card (GadgetVertex m (m / 2)) ≤ 12)
    (β : ℝ) (hβ : 0 < β) (hmβ : 7100000 ≤ β * m)
    (hn : (n : ℝ) ≤ 13 / 2 * m + 13)
    {q : ℕ} (T : RandomizedTester (Fin n × Fin 13) (Option (Fin n)) q)
    (hT : IsGraphTester ((gadgetGraph A h 0).map ι) 13 (β / (2809 * 169)) T) :
    IsImageTester A β (T.map (M130simTree (M130coord A h ι j0) (M130ans A h ι) q)) := by
  have hm : 1 ≤ m := by have := j0.2; omega
  intro b
  have hval : ValidOracle ((gadgetGraph A h b).map ι) 13 (M130mapOracle ι (gadgetOracle A h b)) :=
    M130valid_map _ _ _ ι (gadgetOracle_valid A h b)
  have hdeg := M130degree_of_valid _ _ _ hval
  obtain ⟨h1, h2⟩ := hT _ _ hdeg hval
  rw [M130sim_output, M130sim_output, ← M130oracle_eq A h ι j0 b]
  refine ⟨fun hb => h1 ?_, fun hfar => h2 ?_⟩
  · obtain ⟨f⟩ := gadget_completeness A h b hb
    exact M130iso_map _ _ ι f
  · exact M130sound A h ι K hK hdt hr β hβ hm hmβ hn b hfar

end GraphIsoTesting.FixedGraph

open GraphIsoTesting.FixedGraph in
theorem solution :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
      ∃ H : (n : ℕ) → SimpleGraph (Fin n), ∀ n : ℕ, n₀ ≤ n →
        DegreeBound (H n) 13 ∧
        ∀ (q : ℕ) (T : RandomizedTester (Fin n × Fin 13) (Option (Fin n)) q),
          IsGraphTester (H n) 13 ε₀ T → c * (n : ℝ) ≤ (q : ℝ) := by
  classical
  obtain ⟨δ, hδ, m₀, hsys⟩ := hard_sparse_system
  have hδ' : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  have hδ'1 : min δ (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨β, hβ, m₁, himl⟩ := image_membership_lower_bound (1 / 2) (min δ (1 / 2))
    (by norm_num) (by norm_num) hδ' hδ'1
  obtain ⟨K, hK, hdt⟩ := distance_transfer
  have hex : ∀ m : ℕ, ∃ A : BinaryMatrix m (m / 2),
      m₀ ≤ m → Even m → Sparse36 A ∧ IndependentRowsUpTo A (δ * m) := by
    intro m
    by_cases hc : m₀ ≤ m ∧ Even m
    · obtain ⟨A, hA⟩ := hsys m hc.1 hc.2
      exact ⟨A, fun _ _ => hA⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
  choose Af hAf using hex
  have hcard : ∀ n : ℕ, Fintype.card (GadgetVertex (2 * (n / 13)) (2 * (n / 13) / 2)) =
      13 * (n / 13) := by
    intro n
    simp only [GadgetVertex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    omega
  have hle : ∀ n : ℕ, Fintype.card (GadgetVertex (2 * (n / 13)) (2 * (n / 13) / 2)) ≤
      Fintype.card (Fin n) := by
    intro n; rw [hcard, Fintype.card_fin]; omega
  let ιf : (n : ℕ) → GadgetVertex (2 * (n / 13)) (2 * (n / 13) / 2) ↪ Fin n := fun n =>
    Classical.choice (Function.Embedding.nonempty_of_card_le (hle n))
  let N0 : ℕ := m₀ + m₁ + Nat.ceil (7100000 / β) + 24
  let H : (n : ℕ) → SimpleGraph (Fin n) := fun n =>
    if hc : m₀ ≤ 2 * (n / 13) ∧ Even (2 * (n / 13)) then
      (gadgetGraph (Af (2 * (n / 13))) (hAf (2 * (n / 13)) hc.1 hc.2).1 0).map (ιf n)
    else ⊥
  refine ⟨β / (2809 * 169), by positivity, min δ (1 / 2) / 13, by positivity, 13 * (N0 + 1),
    H, ?_⟩
  intro n hn
  have hN : N0 + 1 ≤ n / 13 := by omega
  have hc : m₀ ≤ 2 * (n / 13) ∧ Even (2 * (n / 13)) := ⟨by omega, even_two_mul _⟩
  have hH : H n = (gadgetGraph (Af (2 * (n / 13))) (hAf (2 * (n / 13)) hc.1 hc.2).1 0).map (ιf n) :=
    dif_pos hc
  rw [hH]
  set m := 2 * (n / 13) with hm
  have hA := hAf m hc.1 hc.2
  refine ⟨?_, ?_⟩
  · exact M130degree_of_valid _ _ _ (M130valid_map _ _ _ (ιf n) (gadgetOracle_valid _ hA.1 0))
  · intro q T hT
    have hm1 : 1 ≤ m := by omega
    let j0 : Fin m := ⟨0, hm1⟩
    have hr : n - Fintype.card (GadgetVertex m (m / 2)) ≤ 12 := by
      rw [hm, hcard]; omega
    have hceil : (Nat.ceil (7100000 / β) : ℝ) ≤ m := by
      have : Nat.ceil (7100000 / β) ≤ m := by omega
      exact_mod_cast this
    have hmβ : 7100000 ≤ β * m := by
      have h1 := Nat.le_ceil (7100000 / β)
      have h2 : 7100000 / β ≤ m := le_trans h1 hceil
      rw [div_le_iff₀ hβ] at h2
      linarith
    have hn' : (n : ℝ) ≤ 13 / 2 * m + 13 := by
      have : 2 * n ≤ 13 * m + 26 := by omega
      have : (2 * n : ℝ) ≤ 13 * m + 26 := by exact_mod_cast this
      linarith
    have hIT := M130core (Af m) hA.1 (ιf n) j0 K hK (hdt m (m / 2) (Af m) hA.1) hr β hβ hmβ hn' T hT
    have hk : ((m / 2 : ℕ) : ℝ) ≤ (1 - 1 / 2) * (m : ℝ) := by
      have : 2 * (m / 2) = m := by omega
      have : (2 * (m / 2 : ℕ) : ℝ) = m := by exact_mod_cast this
      linarith
    have hind : IndependentRowsUpTo (Af m) (min δ (1 / 2) * m) := by
      intro S hS
      apply hA.2 S
      calc (S.card : ℝ) ≤ min δ (1 / 2) * m := hS
        _ ≤ δ * m := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    have hq := himl m (by omega) (m / 2) (Af m) hk hind q _ hIT
    have hnm : (n : ℝ) ≤ 13 * m := by
      have : n ≤ 13 * m := by omega
      exact_mod_cast this
    calc min δ (1 / 2) / 13 * (n : ℝ) ≤ min δ (1 / 2) / 13 * (13 * m) :=
          mul_le_mul_of_nonneg_left hnm (by positivity)
      _ = min δ (1 / 2) * m := by ring
      _ ≤ q := hq.le
