-- Prove2me | solution 1 for DenseProdQSAT.Testing.approximate_growth_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:19:05.845289+00:00
-- url     : https://prove2.me/submissions/e97d26bb-8e38-4460-83f2-833280f58e39

import Definitions.hex_5a.hex_94.Def_DenseProdQSAT_Testing_Approximation
import Definitions.hex_4f.hex_6a.Def_DenseProdQSAT_Testing_Algebra
import Theorems.hex_c8.hex_15.Thm_DenseProdQSAT_Testing_homogeneous_common_root_param
import Theorems.hex_e2.hex_4e.Thm_DenseProdQSAT_Testing_zero_pattern_count
set_option autoImplicit false

-- ===== part minor =====

namespace AG

open Matrix

lemma exists_li_cols {K : Type} [Field K] {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n K) (r : ℕ) (hr : r ≤ A.rank) :
    ∃ J : Fin r → n, LinearIndependent K (fun i => A.col (J i)) := by
  classical
  obtain ⟨b, -, -, hspan, hli⟩ := exists_linearIndepOn_extension (K := K) (v := A.col)
    (linearIndepOn_empty K A.col) (Set.empty_subset Set.univ)
  have hcard : b.toFinset.card = A.rank := by
    rw [rank_eq_finrank_span_cols]
    have h1 := linearIndependent_iff_card_eq_finrank_span.mp hli
    have h2 : Submodule.span K (Set.range (fun x : b => A.col x)) =
        Submodule.span K (Set.range A.col) := by
      apply le_antisymm
      · apply Submodule.span_mono
        rintro _ ⟨x, rfl⟩
        exact ⟨x, rfl⟩
      · rw [Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        have := hspan ⟨x, Set.mem_univ _, rfl⟩
        rwa [← Set.image_eq_range] at *
    rw [Set.toFinset_card, h1, Set.finrank, h2]
  obtain ⟨I, hIb, hIc⟩ := Finset.exists_subset_card_eq (s := b.toFinset) (n := r) (by omega)
  subst hIc
  have hI : LinearIndepOn K A.col (I : Set n) := hli.mono (by
    intro x hx; simpa using hIb hx)
  refine ⟨fun i => (I.equivFin.symm i : n), ?_⟩
  have := hI.comp (I.equivFin.symm) (Equiv.injective _)
  exact this

/-- Minor criterion: `r ≤ rank A` iff some `r × r` minor is nonzero. -/
lemma le_rank_iff_minor {K : Type} [Field K] {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n K) (r : ℕ) :
    r ≤ A.rank ↔ ∃ (I : Fin r → m) (J : Fin r → n), (A.submatrix I J).det ≠ 0 := by
  constructor
  · intro hr
    obtain ⟨J, hJ⟩ := exists_li_cols A r hr
    set B : Matrix m (Fin r) K := A.submatrix id J with hB
    have hBr : B.rank = r := by
      rw [rank_eq_finrank_span_cols]
      have := linearIndependent_iff_card_eq_finrank_span.mp hJ
      rw [Fintype.card_fin] at this
      exact this.symm
    have hBt : r ≤ Bᵀ.rank := by rw [rank_transpose, hBr]
    obtain ⟨I, hI⟩ := exists_li_cols Bᵀ r hBt
    refine ⟨I, J, ?_⟩
    have hu : IsUnit (A.submatrix I J) := by
      rw [← linearIndependent_rows_iff_isUnit]
      convert hI using 1
      funext i j
      rfl
    exact (Matrix.isUnit_iff_isUnit_det _).mp hu |>.ne_zero
  · rintro ⟨I, J, h⟩
    have := rank_of_det_ne_zero h
    rw [Fintype.card_fin] at this
    rw [← this]
    exact rank_submatrix_le A I J

lemma rank_lt_iff_minors {K : Type} [Field K] {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n K) (r : ℕ) :
    A.rank < r ↔ ∀ (I : Fin r → m) (J : Fin r → n), (A.submatrix I J).det = 0 := by
  rw [← not_le, le_rank_iff_minor]
  push Not
  rfl

end AG

-- ===== part A =====

open DenseProdQSAT.Testing

namespace AG

/-- Supports relevant to the extension space on `X` over `F`. -/
abbrev RelSupp (n k : ℕ) (F X : Finset (Fin n)) :=
  {S : Supports n k // X ⊆ S.val ∧ S.val ⊆ F ∪ X}

abbrev RowIdx (n k d : ℕ) (F X : Finset (Fin n)) := Σ S : RelSupp n k F X, Config d S.1.val

def restr {n d : ℕ} {X S : Finset (Fin n)} (h : X ⊆ S) (a : Config d S) : Config d X :=
  fun x => a ⟨x.1, h x.2⟩

lemma mem_F_of {n : ℕ} {F X S : Finset (Fin n)} (hS : S ⊆ F ∪ X) (z : ↥(S \ X)) :
    (z : Fin n) ∈ F := by
  have h := Finset.mem_sdiff.mp z.2
  rcases Finset.mem_union.mp (hS h.1) with h' | h'
  · exact h'
  · exact absurd h' h.2

/-- Symbolic kernel matrix over a `ℂ`-algebra, for a symbolic state `Ψ`. -/
noncomputable def SM {R : Type} [CommRing R] [Algebra ℂ R] {n k d : ℕ} (Φ : Instance n k d)
    (F X : Finset (Fin n)) (Ψ : Fin n → Fin d → R) :
    Matrix (RowIdx n k d F X) (Config d X) R :=
  fun row b => ∑ a : Config d row.1.1.val, algebraMap ℂ R (Φ.projector row.1.1 row.2 a) *
    (if restr row.1.2.1 a = b then
      ∏ z : ↥(row.1.1.val \ X), Ψ z (a ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) else 0)

lemma SM_congr {R : Type} [CommRing R] [Algebra ℂ R] {n k d : ℕ} (Φ : Instance n k d)
    (F X : Finset (Fin n)) (Ψ Ψ' : Fin n → Fin d → R) (h : ∀ z ∈ F, Ψ z = Ψ' z) :
    SM Φ F X Ψ = SM Φ F X Ψ' := by
  funext row b
  unfold SM
  refine Finset.sum_congr rfl (fun a _ => ?_)
  congr 2
  refine Finset.prod_congr rfl (fun z _ => ?_)
  rw [h z (mem_F_of row.1.2.2 z)]

lemma SM_map {R R' : Type} [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R']
    {n k d : ℕ} (Φ : Instance n k d) (F X : Finset (Fin n)) (Ψ : Fin n → Fin d → R)
    (f : R →+* R') (hf : ∀ c : ℂ, f (algebraMap ℂ R c) = algebraMap ℂ R' c) :
    (SM Φ F X Ψ).map f = SM Φ F X (fun z j => f (Ψ z j)) := by
  funext row b
  simp only [Matrix.map_apply, SM, map_sum, map_mul, hf, apply_ite f, map_prod, map_zero]

/-- Concrete kernel matrix. -/
noncomputable abbrev KM {n k d : ℕ} (Φ : Instance n k d) (F X : Finset (Fin n))
    (ψ : States n d) : Matrix (RowIdx n k d F X) (Config d X) ℂ :=
  SM (R := ℂ) Φ F X ψ

lemma KM_mulVec {n k d : ℕ} (Φ : Instance n k d) (F X : Finset (Fin n)) (ψ : States n d)
    (row : RowIdx n k d F X) (u : QVector d X) :
    (KM Φ F X ψ).mulVec u row =
      ((Φ.projector row.1.1).mulVec (MixedTensor X row.1.1.val row.1.2.1 ψ u)) row.2 := by
  classical
  simp only [KM, SM, Matrix.mulVec, dotProduct, Algebra.algebraMap_self, RingHom.id_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [MixedTensor, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [mul_ite, ite_mul, mul_zero, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  unfold restr
  ring

lemma ext_eq_ker {n k d : ℕ} (Φ : Instance n k d) (F X : Finset (Fin n)) (ψ : States n d) :
    ExtensionSpace Φ F X ψ = LinearMap.ker (Matrix.toLin' (KM Φ F X ψ)) := by
  ext u
  rw [LinearMap.mem_ker, Matrix.toLin'_apply]
  unfold ExtensionSpace
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply, Matrix.toLin'_apply]
  constructor
  · intro h
    funext row
    rw [KM_mulVec, h row.1.1 row.1.2.1 row.1.2.2]
    rfl
  · intro h S hXS hSF
    funext c
    have := congrFun h ⟨⟨S, hXS, hSF⟩, c⟩
    rw [KM_mulVec] at this
    exact this

lemma finrank_add_rank {n k d : ℕ} (Φ : Instance n k d) (F X : Finset (Fin n))
    (ψ : States n d) :
    Module.finrank ℂ (ExtensionSpace Φ F X ψ) + (KM Φ F X ψ).rank = d ^ X.card := by
  rw [ext_eq_ker, Matrix.rank, add_comm, ← Matrix.toLin'_apply',
    LinearMap.finrank_range_add_finrank_ker]
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

lemma KM_update_smul {n k d : ℕ} (Φ : Instance n k d) (F X : Finset (Fin n))
    (ψ : States n d) (y : Fin n) (hy : y ∉ X) (w : Fin d → ℂ) (c : ℂ)
    (row : RowIdx n k d F X) (b : Config d X) :
    KM Φ F X (Function.update ψ y (c • w)) row b =
      (if y ∈ row.1.1.val then c else 1) * KM Φ F X (Function.update ψ y w) row b := by
  classical
  simp only [KM, SM, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [mul_left_comm]
  congr 1
  split_ifs with h1 h2 h2
  · -- y ∈ S, product picks up a factor c
    have hyS : y ∈ row.1.1.val \ X := Finset.mem_sdiff.mpr ⟨h2, hy⟩
    have hfac : ∀ z : ↥(row.1.1.val \ X),
        Function.update ψ y (c • w) z (a ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) =
          (if z = ⟨y, hyS⟩ then c else 1) *
            Function.update ψ y w z (a ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) := by
      intro z
      by_cases hz : (z : Fin n) = y
      · have : z = ⟨y, hyS⟩ := Subtype.ext hz
        subst this
        simp
      · have : z ≠ ⟨y, hyS⟩ := fun h => hz (congrArg Subtype.val h)
        simp [hz, this]
    rw [Finset.prod_congr rfl (fun z _ => hfac z), Finset.prod_mul_distrib,
      Finset.prod_ite_eq']
    simp
  · have hfac : ∀ z : ↥(row.1.1.val \ X),
        Function.update ψ y (c • w) z (a ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) =
          Function.update ψ y w z (a ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) := by
      intro z
      have hz : (z : Fin n) ≠ y := by
        intro h; apply h2; rw [← h]; exact (Finset.mem_sdiff.mp z.2).1
      simp [hz]
    rw [Finset.prod_congr rfl (fun z _ => hfac z), one_mul]
  · simp
  · simp

lemma ext_update_smul {n k d : ℕ} (Φ : Instance n k d) (F X : Finset (Fin n))
    (ψ : States n d) (y : Fin n) (hy : y ∉ X) (w : Fin d → ℂ) (c : ℂ) (hc : c ≠ 0) :
    ExtensionSpace Φ F X (Function.update ψ y (c • w)) =
      ExtensionSpace Φ F X (Function.update ψ y w) := by
  rw [ext_eq_ker, ext_eq_ker]
  ext u
  simp only [LinearMap.mem_ker, Matrix.toLin'_apply]
  have key : ∀ row, (KM Φ F X (Function.update ψ y (c • w))).mulVec u row =
      (if y ∈ row.1.1.val then c else 1) * (KM Φ F X (Function.update ψ y w)).mulVec u row := by
    intro row
    simp only [Matrix.mulVec, dotProduct, KM_update_smul Φ F X ψ y hy w c, mul_assoc,
      Finset.mul_sum]
  constructor
  · intro h; funext row
    have := congrFun h row
    rw [key] at this
    have hne : (if y ∈ row.1.1.val then c else 1) ≠ 0 := by split_ifs <;> simp [hc]
    exact (mul_eq_zero.mp this).resolve_left hne
  · intro h; funext row
    rw [key, congrFun h row]
    simp

lemma rank_update_smul {n k d : ℕ} (Φ : Instance n k d) (F X : Finset (Fin n))
    (ψ : States n d) (y : Fin n) (hy : y ∉ X) (w : Fin d → ℂ) (c : ℂ) (hc : c ≠ 0) :
    (KM Φ F X (Function.update ψ y (c • w))).rank =
      (KM Φ F X (Function.update ψ y w)).rank := by
  have h1 := finrank_add_rank Φ F X (Function.update ψ y (c • w))
  have h2 := finrank_add_rank Φ F X (Function.update ψ y w)
  rw [ext_update_smul Φ F X ψ y hy w c hc] at h1
  omega

end AG

-- ===== part B =====

open DenseProdQSAT.Testing

namespace AG

/-- Weighted rank sum `Σ_ℓ [X_ℓ ≠ ∅] d^{k-1-|X_ℓ|} rank M(X_ℓ)`. -/
noncomputable def wrank {n k d L : ℕ} (Φ : Instance n k d) (F : Finset (Fin n))
    (sets : Fin L → Finset (Fin n)) (ψ : States n d) : ℕ :=
  ∑ ℓ, if (sets ℓ).Nonempty then d ^ (k - 1 - (sets ℓ).card) * (KM Φ F (sets ℓ) ψ).rank else 0

def cnt {n L : ℕ} (sets : Fin L → Finset (Fin n)) : ℕ :=
  ∑ ℓ, if (sets ℓ).Nonempty then 1 else 0

lemma AP_eq {n k d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (Φ : Instance n k d) (F : List (Fin n))
    (ψ : States n d) (Q : ApproximatingCollection n k L F.toFinset) :
    ApproxPotential Φ F ψ Q = Real.exp d * (n : ℝ) ^ (k - 1) / (L * (d : ℝ) ^ (k - 1)) *
      (((cnt Q.sets * d ^ (k - 1) : ℕ) : ℝ) - (wrank Φ F.toFinset Q.sets ψ : ℝ)) := by
  classical
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hterm : ∀ ℓ, (if (Q.sets ℓ).Nonempty then
      ((d : ℝ) ^ (Q.sets ℓ).card)⁻¹ *
        Module.finrank ℂ (ExtensionSpace Φ F.toFinset (Q.sets ℓ) ψ) else 0) =
      ((if (Q.sets ℓ).Nonempty then (d : ℝ) ^ (k - 1) else 0) -
        ((if (Q.sets ℓ).Nonempty then
          d ^ (k - 1 - (Q.sets ℓ).card) * (KM Φ F.toFinset (Q.sets ℓ) ψ).rank else 0 : ℕ) : ℝ))
        / (d : ℝ) ^ (k - 1) := by
    intro ℓ
    split_ifs with h
    · have hfr := finrank_add_rank Φ F.toFinset (Q.sets ℓ) ψ
      have hc : (Q.sets ℓ).card ≤ k - 1 := Q.small ℓ
      have hfr' : (Module.finrank ℂ (ExtensionSpace Φ F.toFinset (Q.sets ℓ) ψ) : ℝ) =
          (d : ℝ) ^ (Q.sets ℓ).card - (KM Φ F.toFinset (Q.sets ℓ) ψ).rank := by
        have : ((Module.finrank ℂ (ExtensionSpace Φ F.toFinset (Q.sets ℓ) ψ) +
            (KM Φ F.toFinset (Q.sets ℓ) ψ).rank : ℕ) : ℝ) = ((d ^ (Q.sets ℓ).card : ℕ) : ℝ) := by
          rw [hfr]
        push_cast at this
        linarith
      have hsplit : (d : ℝ) ^ (k - 1) = (d : ℝ) ^ (k - 1 - (Q.sets ℓ).card) *
          (d : ℝ) ^ (Q.sets ℓ).card := by
        rw [← pow_add]; congr 1; omega
      rw [hfr', hsplit]
      push_cast
      have h1 : (0 : ℝ) < (d : ℝ) ^ (Q.sets ℓ).card := pow_pos hdpos _
      have h2 : (0 : ℝ) < (d : ℝ) ^ (k - 1 - (Q.sets ℓ).card) := pow_pos hdpos _
      field_simp
    · simp
  unfold ApproxPotential
  simp only [hterm]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  have hpos : (0 : ℝ) < (d : ℝ) ^ (k - 1) := pow_pos hdpos _
  unfold wrank cnt
  push_cast
  rw [Finset.sum_mul]
  have : ∀ ℓ, ((if (Q.sets ℓ).Nonempty then (1 : ℝ) else 0) * (d : ℝ) ^ (k - 1)) =
      (if (Q.sets ℓ).Nonempty then (d : ℝ) ^ (k - 1) else 0) := by
    intro ℓ; split_ifs <;> simp
  simp only [this]
  field_simp

noncomputable def thr (β : ℝ) (cA cB σA : ℕ) : ℕ := ⌈β - cA + cB + σA⌉₊

lemma drop_lt_iff {n k d L : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hL : 1 ≤ L)
    (Φ : Instance n k d) (Q : CollectionFamily n k L) (F : List (Fin n)) (ψ : States n d)
    (y : Fin n) (v : Fin d → ℂ) (θ : ℝ) :
    ApproxDrop Φ Q F ψ y v < θ * (n : ℝ) ^ (k - 1) ↔
      wrank Φ (F ++ [y]).toFinset (Q (F ++ [y])).sets (Function.update ψ y v) <
        thr (θ * L * (d : ℝ) ^ (k - 1) / Real.exp d)
          (cnt (Q F).sets * d ^ (k - 1)) (cnt (Q (F ++ [y])).sets * d ^ (k - 1))
          (wrank Φ F.toFinset (Q F).sets ψ) := by
  unfold ApproxDrop thr
  rw [AP_eq hd hL, AP_eq hd hL, Nat.lt_ceil]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hK : 0 < Real.exp d * (n : ℝ) ^ (k - 1) / (L * (d : ℝ) ^ (k - 1)) := by positivity
  set K0 := Real.exp d * (n : ℝ) ^ (k - 1) / (L * (d : ℝ) ^ (k - 1)) with hK0
  have hθ : θ * (n : ℝ) ^ (k - 1) = K0 * (θ * L * (d : ℝ) ^ (k - 1) / Real.exp d) := by
    rw [hK0]; field_simp
  rw [hθ, ← mul_sub, mul_lt_mul_iff_right₀ hK]
  constructor <;> intro h <;> linarith

end AG

-- ===== part C =====

namespace AG

open MvPolynomial

lemma intCast_eq_C {σ R : Type} [CommRing R] (z : ℤ) :
    ((z : MvPolynomial σ R)) = C (z : R) := by simp

lemma det_isHomogeneous {σ R : Type} [CommRing R] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (MvPolynomial σ R)) (δ : Fin r → ℕ)
    (h : ∀ i j, (M i j).IsHomogeneous (δ i)) : M.det.IsHomogeneous (∑ i, δ i) := by
  rw [Matrix.det_apply']
  apply IsHomogeneous.sum
  intro p _
  have hp : (∏ i, M (p i) i).IsHomogeneous (∑ i, δ (p i)) :=
    IsHomogeneous.prod _ _ _ (fun i _ => h (p i) i)
  rw [Equiv.sum_comp p δ] at hp
  rw [intCast_eq_C]
  exact hp.C_mul _

/-- coefficient-degree bound for polynomials over polynomials -/
def CDle {σ κ R : Type} [CommRing R] (e : ℕ) (G : MvPolynomial σ (MvPolynomial κ R)) : Prop :=
  ∀ m, (G.coeff m).totalDegree ≤ e

lemma CDle_mono {σ κ R : Type} [CommRing R] {e e' : ℕ} {G : MvPolynomial σ (MvPolynomial κ R)}
    (h : CDle e G) (he : e ≤ e') : CDle e' G := fun m => (h m).trans he

lemma CDle_zero {σ κ R : Type} [CommRing R] (e : ℕ) :
    CDle e (0 : MvPolynomial σ (MvPolynomial κ R)) := by
  intro m; simp

lemma CDle_C {σ κ R : Type} [CommRing R] {e : ℕ} (a : MvPolynomial κ R)
    (h : a.totalDegree ≤ e) : CDle e (C a : MvPolynomial σ (MvPolynomial κ R)) := by
  classical
  intro m
  rw [coeff_C]
  split_ifs
  · exact h
  · simp

lemma CDle_X {σ κ R : Type} [CommRing R] (j : σ) :
    CDle 0 (X j : MvPolynomial σ (MvPolynomial κ R)) := by
  classical
  intro m
  rw [coeff_X']
  split_ifs <;> simp

lemma CDle_add {σ κ R : Type} [CommRing R] {e : ℕ} {f g : MvPolynomial σ (MvPolynomial κ R)}
    (hf : CDle e f) (hg : CDle e g) : CDle e (f + g) := by
  intro m
  rw [coeff_add]
  exact (totalDegree_add _ _).trans (max_le (hf m) (hg m))

lemma CDle_sum {σ κ R ι : Type} [CommRing R] {e : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial σ (MvPolynomial κ R)) (h : ∀ i ∈ s, CDle e (f i)) :
    CDle e (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CDle_zero (σ := σ) (κ := κ) (R := R) e
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact CDle_add (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma CDle_mul {σ κ R : Type} [CommRing R] {e₁ e₂ : ℕ} {f g : MvPolynomial σ (MvPolynomial κ R)}
    (hf : CDle e₁ f) (hg : CDle e₂ g) : CDle (e₁ + e₂) (f * g) := by
  classical
  intro m
  rw [coeff_mul]
  refine (totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le (fun x _ => ?_)
  exact (totalDegree_mul _ _).trans (add_le_add (hf _) (hg _))

lemma CDle_one {σ κ R : Type} [CommRing R] :
    CDle 0 (1 : MvPolynomial σ (MvPolynomial κ R)) := by
  have := CDle_C (σ := σ) (1 : MvPolynomial κ R) (e := 0) (by simp)
  simpa using this

lemma CDle_prod {σ κ R ι : Type} [CommRing R] (s : Finset ι) (e : ι → ℕ)
    (f : ι → MvPolynomial σ (MvPolynomial κ R)) (h : ∀ i ∈ s, CDle (e i) (f i)) :
    CDle (∑ i ∈ s, e i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CDle_one (σ := σ) (κ := κ) (R := R)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact CDle_mul (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma CDle_det {σ κ R : Type} [CommRing R] {r e : ℕ}
    (M : Matrix (Fin r) (Fin r) (MvPolynomial σ (MvPolynomial κ R)))
    (h : ∀ i j, CDle e (M i j)) : CDle (r * e) M.det := by
  rw [Matrix.det_apply']
  apply CDle_sum
  intro p _
  have hp := CDle_prod Finset.univ (fun _ => e) (fun i => M (p i) i) (fun i _ => h (p i) i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hp
  have hC : ((Equiv.Perm.sign p : ℤ) : MvPolynomial σ (MvPolynomial κ R)) =
      C ((Equiv.Perm.sign p : ℤ) : MvPolynomial κ R) := by simp
  rw [hC]
  have := CDle_mul (CDle_C (σ := σ) (e := 0) ((Equiv.Perm.sign p : ℤ) : MvPolynomial κ R)
    (by
      have : ((Equiv.Perm.sign p : ℤ) : MvPolynomial κ R) = C ((Equiv.Perm.sign p : ℤ) : R) := by
        simp
      rw [this, totalDegree_C])) hp
  simpa using this

/-- Weighted rank sum below `s` iff every admissible product of minors vanishes. -/
lemma wsum_lt_iff {L D0 : ℕ} {rows cols : Fin L → Type} [∀ ℓ, Fintype (rows ℓ)]
    [∀ ℓ, Fintype (cols ℓ)] [∀ ℓ, DecidableEq (rows ℓ)] [∀ ℓ, DecidableEq (cols ℓ)]
    (M : ∀ ℓ, Matrix (rows ℓ) (cols ℓ) ℂ) (w cap : Fin L → ℕ) (hcap : ∀ ℓ, cap ℓ ≤ D0)
    (hrk : ∀ ℓ, (M ℓ).rank ≤ cap ℓ) (s : ℕ) :
    (∑ ℓ, w ℓ * (M ℓ).rank < s) ↔
      ∀ τ : Fin L → Fin (D0 + 1), (∀ ℓ, (τ ℓ : ℕ) ≤ cap ℓ) → s ≤ ∑ ℓ, w ℓ * (τ ℓ : ℕ) →
        ∀ ch : ∀ ℓ, (Fin (τ ℓ) → rows ℓ) × (Fin (τ ℓ) → cols ℓ),
          ∏ ℓ, ((M ℓ).submatrix (ch ℓ).1 (ch ℓ).2).det = 0 := by
  constructor
  · intro hlt τ _ hs ch
    by_contra hne
    rw [Finset.prod_eq_zero_iff] at hne
    push Not at hne
    have hle : ∀ ℓ, (τ ℓ : ℕ) ≤ (M ℓ).rank := fun ℓ =>
      (le_rank_iff_minor (M ℓ) _).mpr ⟨_, _, hne ℓ (Finset.mem_univ _)⟩
    have : ∑ ℓ, w ℓ * (τ ℓ : ℕ) ≤ ∑ ℓ, w ℓ * (M ℓ).rank :=
      Finset.sum_le_sum (fun ℓ _ => Nat.mul_le_mul_left _ (hle ℓ))
    omega
  · intro h
    by_contra hge
    push Not at hge
    let τ : Fin L → Fin (D0 + 1) := fun ℓ => ⟨(M ℓ).rank, by have := hrk ℓ; have := hcap ℓ; omega⟩
    have hex : ∀ ℓ, ∃ IJ : (Fin (τ ℓ) → rows ℓ) × (Fin (τ ℓ) → cols ℓ),
        ((M ℓ).submatrix IJ.1 IJ.2).det ≠ 0 := by
      intro ℓ
      obtain ⟨I, J, hIJ⟩ := (le_rank_iff_minor (M ℓ) (τ ℓ)).mp le_rfl
      exact ⟨(I, J), hIJ⟩
    choose ch hch using hex
    have := h τ (fun ℓ => hrk ℓ) hge ch
    rw [Finset.prod_eq_zero_iff] at this
    obtain ⟨ℓ, _, hℓ⟩ := this
    exact hch ℓ hℓ

end AG

-- ===== part arith =====

namespace AG

lemma choose_mul_le (r B : ℕ) : (((r * B).choose r : ℕ) : ℝ) ≤ ((3 * B : ℕ) : ℝ) ^ r := by
  have h1 : (((r * B).choose r : ℕ) : ℝ) ≤ ((r * B : ℕ) : ℝ) ^ r / (r.factorial : ℝ) :=
    Nat.choose_le_pow_div r (r * B)
  have h2 : ((r : ℝ) ^ r / (r.factorial : ℝ)) ≤ Real.exp r :=
    Real.pow_div_factorial_le_exp (r : ℝ) (Nat.cast_nonneg r) r
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have h3 : ((r * B : ℕ) : ℝ) ^ r / (r.factorial : ℝ) =
      (B : ℝ) ^ r * ((r : ℝ) ^ r / (r.factorial : ℝ)) := by
    push_cast; rw [mul_pow]; ring
  have he : Real.exp r = Real.exp 1 ^ r := (Real.exp_one_pow r).symm
  have he3 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9; norm_num at this; linarith
  calc (((r * B).choose r : ℕ) : ℝ) ≤ ((r * B : ℕ) : ℝ) ^ r / (r.factorial : ℝ) := h1
    _ = (B : ℝ) ^ r * ((r : ℝ) ^ r / (r.factorial : ℝ)) := h3
    _ ≤ (B : ℝ) ^ r * Real.exp r :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (Nat.cast_nonneg _) _)
    _ = (B : ℝ) ^ r * Real.exp 1 ^ r := by rw [he]
    _ = ((B : ℝ) * Real.exp 1) ^ r := by rw [mul_pow]
    _ ≤ ((3 * B : ℕ) : ℝ) ^ r := by
        apply pow_le_pow_left₀ (by positivity)
        push_cast
        nlinarith [(Nat.cast_nonneg B : (0 : ℝ) ≤ B)]

lemma final_arith (k d L m T Dn : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (hDn : Dn ≤ (3 * (L * d ^ (k - 1) + 1)) ^ (2 ^ (d + 1))) :
    (((((T + 1) * L * (d ^ (k - 1) + 1) + m * (T + 1) * (L * d ^ (k - 1) + 1)) *
        (2 * (k * (L * d ^ (k - 1))) * (Dn + 1)) + 2 * d * T).choose (2 * d * T) : ℕ) : ℝ) ≤
      ((60 * k * 6 ^ (2 ^ (d + 1)) : ℝ) * ((L * d ^ (k - 1) : ℕ) : ℝ) ^ (2 ^ (d + 1) + 2) * m) ^
        (2 * d * T) := by
  set N := L * d ^ (k - 1) with hNdef
  set P := 2 ^ (d + 1) with hP
  set D0 := d ^ (k - 1) with hD0
  have hD0pos : 1 ≤ D0 := Nat.one_le_pow _ _ hd
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT; simp
  -- B := 20 k 6^P N^(P+2) m
  set B := 20 * k * 6 ^ P * N ^ (P + 2) * m with hB
  have hsc : (T + 1) * L * (D0 + 1) + m * (T + 1) * (N + 1) ≤ 4 * N * m * (2 * d * T) := by
    have e1 : L * (D0 + 1) ≤ 2 * N := by rw [hNdef]; nlinarith
    have e2 : m * (N + 1) ≤ 2 * N * m := by nlinarith
    have e3 : T + 1 ≤ 2 * d * T := by nlinarith
    calc (T + 1) * L * (D0 + 1) + m * (T + 1) * (N + 1)
        = (T + 1) * (L * (D0 + 1) + m * (N + 1)) := by ring
      _ ≤ (2 * d * T) * (2 * N + 2 * N * m) := Nat.mul_le_mul e3 (Nat.add_le_add e1 e2)
      _ ≤ (2 * d * T) * (4 * N * m) := by apply Nat.mul_le_mul_left; nlinarith
      _ = 4 * N * m * (2 * d * T) := by ring
  have hpowP : 1 ≤ (6 * N) ^ P := Nat.one_le_pow _ _ (by omega)
  have hDg : 2 * (k * N) * (Dn + 1) ≤ 4 * k * 6 ^ P * N ^ (P + 1) := by
    have h3 : 3 * (N + 1) ≤ 6 * N := by omega
    have hD' : Dn ≤ (6 * N) ^ P := hDn.trans (Nat.pow_le_pow_left h3 _)
    calc 2 * (k * N) * (Dn + 1) ≤ 2 * (k * N) * (2 * (6 * N) ^ P) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 4 * k * 6 ^ P * N ^ (P + 1) := by rw [mul_pow, pow_succ]; ring
  have hDg1 : 1 ≤ 2 * (k * N) * (Dn + 1) := by
    have : 1 ≤ k * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    nlinarith
  have htop : ((T + 1) * L * (D0 + 1) + m * (T + 1) * (N + 1)) *
      (2 * (k * N) * (Dn + 1)) + 2 * d * T ≤ (2 * d * T) * B := by
    set Dg := 2 * (k * N) * (Dn + 1)
    have hNm : 1 ≤ N * m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    calc _ ≤ 4 * N * m * (2 * d * T) * Dg + 2 * d * T := by
          apply Nat.add_le_add_right; exact Nat.mul_le_mul_right _ hsc
      _ ≤ 4 * N * m * (2 * d * T) * Dg + (2 * d * T) * (N * m * Dg) := by
          apply Nat.add_le_add_left
          have : 1 ≤ N * m * Dg := Nat.one_le_iff_ne_zero.mpr
            (Nat.mul_ne_zero (by omega) (by omega))
          exact Nat.le_mul_of_pos_right (2 * d * T) this
      _ = (2 * d * T) * (5 * (N * m) * Dg) := by ring
      _ ≤ (2 * d * T) * (5 * (N * m) * (4 * k * 6 ^ P * N ^ (P + 1))) := by
          apply Nat.mul_le_mul_left; exact Nat.mul_le_mul_left _ hDg
      _ = (2 * d * T) * B := by rw [hB, pow_succ N (P + 1)]; ring
  calc _ ≤ ((((2 * d * T) * B).choose (2 * d * T) : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_le_choose _ htop
    _ ≤ ((3 * B : ℕ) : ℝ) ^ (2 * d * T) := choose_mul_le _ _
    _ = _ := by rw [hB]; push_cast; ring

end AG

-- ===== part D =====

open DenseProdQSAT.Testing MvPolynomial

namespace AG

noncomputable def linF {n d : ℕ} (Fs : Finset (Fin n)) (z : Fin n) (j : Fin d) :
    MvPolynomial (AmplitudeIndex d Fs) ℂ :=
  if h : z ∈ Fs then X (⟨z, h⟩, j, false) + C Complex.I * X (⟨z, h⟩, j, true) else 0

def pc {n d : ℕ} (Fs : Finset (Fin n)) (ψ : States n d) : AmplitudeIndex d Fs → ℂ :=
  fun a => (RealAmplitudes Fs ψ a : ℂ)

lemma eval_linF {n d : ℕ} (Fs : Finset (Fin n)) (ψ : States n d) (z : Fin n) (hz : z ∈ Fs)
    (j : Fin d) : eval (pc Fs ψ) (linF Fs z j) = ψ z j := by
  simp only [linF, hz, dif_pos, eval_add, eval_X, eval_mul, eval_C, pc, RealAmplitudes]
  simp only [Bool.false_eq_true, if_false, if_true]
  rw [mul_comm]
  exact Complex.re_add_im _

lemma linF_homog {n d : ℕ} (Fs : Finset (Fin n)) (z : Fin n) (j : Fin d) :
    (linF Fs z j).IsHomogeneous 1 := by
  unfold linF
  split_ifs
  · exact (isHomogeneous_X ℂ _).add ((isHomogeneous_X ℂ _).C_mul _)
  · exact isHomogeneous_zero _ _ _

lemma linF_deg {n d : ℕ} (Fs : Finset (Fin n)) (z : Fin n) (j : Fin d) :
    (linF Fs z j).totalDegree ≤ 1 := (linF_homog Fs z j).totalDegree_le

/-- general homogeneity of symbolic kernel-matrix entries -/
lemma SM_homog {σ S : Type} [CommRing S] [Algebra ℂ S] {n k d : ℕ} (Φ : Instance n k d)
    (F X : Finset (Fin n)) (Ψ : Fin n → Fin d → MvPolynomial σ S) (δz : Fin n → ℕ)
    (h : ∀ z j, (Ψ z j).IsHomogeneous (δz z)) (row : RowIdx n k d F X) (b : Config d X) :
    (SM Φ F X Ψ row b).IsHomogeneous (∑ z : ↥(row.1.1.val \ X), δz z) := by
  unfold SM
  apply IsHomogeneous.sum
  intro a _
  rw [MvPolynomial.algebraMap_apply]
  have := IsHomogeneous.C_mul (φ := if restr row.1.2.1 a = b then
      ∏ z : ↥(row.1.1.val \ X), Ψ z (a ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) else 0)
    (m := ∑ z : ↥(row.1.1.val \ X), δz z) ?_ (algebraMap ℂ S (Φ.projector row.1.1 row.2 a))
  · exact this
  split_ifs
  · exact IsHomogeneous.prod _ _ _ (fun z _ => h z _)
  · exact isHomogeneous_zero _ _ _

/-- A-side symbolic state. -/
noncomputable def ΨA {n d : ℕ} (Fs : Finset (Fin n)) :
    Fin n → Fin d → MvPolynomial (AmplitudeIndex d Fs) ℂ := fun z j => linF Fs z j

/-- B-side symbolic state: the new qudit `y` carries the variables `v`. -/
noncomputable def ΨB {n d : ℕ} (Fs : Finset (Fin n)) (y : Fin n) :
    Fin n → Fin d → MvPolynomial (Fin d) (MvPolynomial (AmplitudeIndex d Fs) ℂ) :=
  fun z j => if z = y then X j else C (linF Fs z j)

noncomputable def evB {κ : Type} {d : ℕ} (p : κ → ℂ) (v : Fin d → ℂ) :
    MvPolynomial (Fin d) (MvPolynomial κ ℂ) →+* ℂ :=
  (eval v).comp (map (eval p))

lemma evB_alg {κ : Type} {d : ℕ} (p : κ → ℂ) (v : Fin d → ℂ) (c : ℂ) :
    evB p v (algebraMap ℂ (MvPolynomial (Fin d) (MvPolynomial κ ℂ)) c) = c := by
  simp [evB, MvPolynomial.algebraMap_apply]

lemma eval_alg {κ : Type} (p : κ → ℂ) (c : ℂ) :
    (eval p : MvPolynomial κ ℂ →+* ℂ) (algebraMap ℂ (MvPolynomial κ ℂ) c) = c := by
  simp [MvPolynomial.algebraMap_apply]

lemma SMA_eval {n k d : ℕ} (Φ : Instance n k d) (Fs Fa X : Finset (Fin n)) (hFa : Fa ⊆ Fs)
    (ψ : States n d) : (SM Φ Fa X (ΨA (d := d) Fs)).map (eval (pc Fs ψ)) = KM Φ Fa X ψ := by
  rw [SM_map Φ Fa X _ _ (eval_alg _)]
  apply SM_congr
  intro z hz
  funext j
  exact eval_linF Fs ψ z (hFa hz) j

lemma SMB_eval {n k d : ℕ} (Φ : Instance n k d) (Fs Fb X : Finset (Fin n)) (y : Fin n)
    (hFb : Fb ⊆ insert y Fs) (ψ : States n d) (v : Fin d → ℂ) :
    (SM Φ Fb X (ΨB Fs y)).map (evB (pc Fs ψ) v) = KM Φ Fb X (Function.update ψ y v) := by
  rw [SM_map Φ Fb X _ _ (evB_alg _ _)]
  apply SM_congr
  intro z hz
  funext j
  by_cases hzy : z = y
  · subst hzy; simp [ΨB, evB]
  · have hzF : z ∈ Fs := by
      have := hFb hz
      rw [Finset.mem_insert] at this
      exact this.resolve_left hzy
    simp only [ΨB, hzy, if_false, Function.update_of_ne hzy]
    simp only [evB, RingHom.coe_comp, Function.comp_apply, map_C, eval_C]
    exact eval_linF Fs ψ z hzF j

/-- admissible weight tuples -/
def Tup {n : ℕ} (k d L : ℕ) (sets : Fin L → Finset (Fin n)) (s : ℕ) : Type :=
  {τ : Fin L → Fin (d ^ (k - 1) + 1) // (∀ ℓ, (τ ℓ : ℕ) ≤ d ^ (sets ℓ).card) ∧
    s ≤ ∑ ℓ, (if (sets ℓ).Nonempty then d ^ (k - 1 - (sets ℓ).card) else 0) * (τ ℓ : ℕ)}

noncomputable instance {n : ℕ} (k d L : ℕ) (sets : Fin L → Finset (Fin n)) (s : ℕ) :
    Fintype (Tup k d L sets s) := by
  classical
  unfold Tup
  infer_instance

abbrev Choice {n : ℕ} (k d L : ℕ) (Fb : Finset (Fin n)) (sets : Fin L → Finset (Fin n))
    (s : ℕ) (τ : Tup k d L sets s) : Type :=
  ∀ ℓ, (Fin (τ.1 ℓ) → RowIdx n k d Fb (sets ℓ)) × (Fin (τ.1 ℓ) → Config d (sets ℓ))

abbrev GIdx {n : ℕ} (k d L : ℕ) (Fa Fb : Finset (Fin n)) (y : Fin n)
    (sets : Fin L → Finset (Fin n)) (s : ℕ) : Type :=
  RowIdx n k d Fa {y} ⊕ (Σ τ : Tup k d L sets s, Choice k d L Fb sets s τ)

noncomputable def Gsys {n k d L : ℕ} (Φ : Instance n k d) (Fs Fa Fb : Finset (Fin n))
    (y : Fin n) (sets : Fin L → Finset (Fin n)) (s : ℕ) :
    GIdx k d L Fa Fb y sets s → MvPolynomial (Fin d) (MvPolynomial (AmplitudeIndex d Fs) ℂ)
  | Sum.inl ρ => ∑ b : Config d ({y} : Finset (Fin n)),
      C (SM Φ Fa {y} (ΨA Fs) ρ b) * X (b ⟨y, Finset.mem_singleton_self y⟩)
  | Sum.inr ⟨τ, ch⟩ => ∏ ℓ, ((SM Φ Fb (sets ℓ) (ΨB Fs y)).submatrix (ch ℓ).1 (ch ℓ).2).det

lemma Gsys_sem {n k d L : ℕ} (hd : 1 ≤ d) (Φ : Instance n k d) (Fs Fa Fb : Finset (Fin n))
    (y : Fin n) (sets : Fin L → Finset (Fin n)) (hsets : ∀ ℓ, (sets ℓ).card ≤ k - 1)
    (s : ℕ) (hFa : Fa ⊆ Fs) (hFb : Fb ⊆ insert y Fs) (ψ : States n d) (v : Fin d → ℂ) :
    (∀ i, evB (pc Fs ψ) v (Gsys Φ Fs Fa Fb y sets s i) = 0) ↔
      ((fun a : Config d ({y} : Finset (Fin n)) => v (a ⟨y, Finset.mem_singleton_self y⟩)) ∈
          ExtensionSpace Φ Fa {y} ψ ∧
        wrank Φ Fb sets (Function.update ψ y v) < s) := by
  classical
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [ext_eq_ker, LinearMap.mem_ker, Matrix.toLin'_apply]
      funext ρ
      have := h (Sum.inl ρ)
      simp only [Gsys, map_sum, map_mul] at this
      rw [Pi.zero_apply, ← this]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      congr 1
      · rw [← SMA_eval Φ Fs Fa {y} hFa ψ]
        simp [evB]
      · simp [evB]
    · unfold wrank
      have hw : ∀ ℓ, (if (sets ℓ).Nonempty then
          d ^ (k - 1 - (sets ℓ).card) * (KM Φ Fb (sets ℓ) (Function.update ψ y v)).rank else 0)
          = (if (sets ℓ).Nonempty then d ^ (k - 1 - (sets ℓ).card) else 0) *
            (KM Φ Fb (sets ℓ) (Function.update ψ y v)).rank := by
        intro ℓ; split_ifs <;> simp
      simp only [hw]
      rw [wsum_lt_iff (D0 := d ^ (k - 1)) (fun ℓ => KM Φ Fb (sets ℓ) (Function.update ψ y v))
        _ (fun ℓ => d ^ (sets ℓ).card)
        (fun ℓ => Nat.pow_le_pow_right hd (hsets ℓ))
        (fun ℓ => by
          have := Matrix.rank_le_card_width (KM Φ Fb (sets ℓ) (Function.update ψ y v))
          simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using this)]
      intro τ hτ hs ch
      have := h (Sum.inr ⟨⟨τ, hτ, hs⟩, ch⟩)
      simp only [Gsys, map_prod, RingHom.map_det, RingHom.mapMatrix_apply] at this
      rw [← this]
      refine Finset.prod_congr rfl (fun ℓ _ => ?_)
      rw [← Matrix.submatrix_map, SMB_eval Φ Fs Fb (sets ℓ) y hFb ψ v]
  · rintro ⟨hc, hw⟩ i
    rcases i with ρ | ⟨⟨τ, hτ, hs⟩, ch⟩
    · rw [ext_eq_ker, LinearMap.mem_ker, Matrix.toLin'_apply] at hc
      have := congrFun hc ρ
      rw [Pi.zero_apply] at this
      simp only [Gsys, map_sum, map_mul]
      rw [← this]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      congr 1
      · rw [← SMA_eval Φ Fs Fa {y} hFa ψ]
        simp [evB]
      · simp [evB]
    · unfold wrank at hw
      have hw' : ∀ ℓ, (if (sets ℓ).Nonempty then
          d ^ (k - 1 - (sets ℓ).card) * (KM Φ Fb (sets ℓ) (Function.update ψ y v)).rank else 0)
          = (if (sets ℓ).Nonempty then d ^ (k - 1 - (sets ℓ).card) else 0) *
            (KM Φ Fb (sets ℓ) (Function.update ψ y v)).rank := by
        intro ℓ; split_ifs <;> simp
      simp only [hw'] at hw
      rw [wsum_lt_iff (D0 := d ^ (k - 1)) (fun ℓ => KM Φ Fb (sets ℓ) (Function.update ψ y v))
        _ (fun ℓ => d ^ (sets ℓ).card)
        (fun ℓ => Nat.pow_le_pow_right hd (hsets ℓ))
        (fun ℓ => by
          have := Matrix.rank_le_card_width (KM Φ Fb (sets ℓ) (Function.update ψ y v))
          simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using this)] at hw
      have := hw τ hτ hs ch
      simp only [Gsys, map_prod, RingHom.map_det, RingHom.mapMatrix_apply]
      rw [← this]
      refine Finset.prod_congr rfl (fun ℓ _ => ?_)
      rw [← Matrix.submatrix_map, SMB_eval Φ Fs Fb (sets ℓ) y hFb ψ v]

end AG

-- ===== part E =====

open DenseProdQSAT.Testing MvPolynomial

namespace AG

lemma card_sdiff_le_k {n k : ℕ} (S : Supports n k) (X : Finset (Fin n)) :
    (S.val \ X).card ≤ k :=
  (Finset.card_le_card Finset.sdiff_subset).trans S.2.2

lemma sum_ind_le_one {n : ℕ} (S X : Finset (Fin n)) (y : Fin n) :
    ∑ z : ↥(S \ X), (if (z : Fin n) = y then 1 else 0) ≤ 1 := by
  classical
  rw [Finset.sum_coe_sort (S \ X) (fun x => if x = y then 1 else 0), Finset.sum_ite_eq']
  split_ifs <;> simp

lemma ΨB_homog {n d : ℕ} (Fs : Finset (Fin n)) (y : Fin n) (z : Fin n) (j : Fin d) :
    (ΨB Fs y z j).IsHomogeneous (if z = y then 1 else 0) := by
  unfold ΨB
  split_ifs
  · exact isHomogeneous_X _ _
  · exact isHomogeneous_C _ _

lemma SMA_deg {n k d : ℕ} (Φ : Instance n k d) (Fs F X : Finset (Fin n))
    (row : RowIdx n k d F X) (b : Config d X) :
    (SM Φ F X (ΨA (d := d) Fs) row b).totalDegree ≤ k := by
  have h := SM_homog Φ F X (ΨA (d := d) Fs) (fun _ => 1) (fun z j => linF_homog Fs z j) row b
  refine h.totalDegree_le.trans ?_
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_coe]
  exact card_sdiff_le_k _ _

lemma SMB_CD {n k d : ℕ} (Φ : Instance n k d) (Fs F X : Finset (Fin n)) (y : Fin n)
    (row : RowIdx n k d F X) (b : Config d X) :
    CDle k (SM Φ F X (ΨB (d := d) Fs y) row b) := by
  unfold SM
  apply CDle_sum
  intro a _
  rw [MvPolynomial.algebraMap_apply]
  have h0 : CDle 0 (C (algebraMap ℂ (MvPolynomial (AmplitudeIndex d Fs) ℂ)
      (Φ.projector row.1.1 row.2 a)) :
        MvPolynomial (Fin d) (MvPolynomial (AmplitudeIndex d Fs) ℂ)) :=
    CDle_C _ (by rw [MvPolynomial.algebraMap_eq, totalDegree_C])
  have h1 : CDle k (if restr row.1.2.1 a = b then
      ∏ z : ↥(row.1.1.val \ X), ΨB (d := d) Fs y z (a ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩)
      else 0) := by
    split_ifs
    · have := CDle_prod (Finset.univ : Finset ↥(row.1.1.val \ X)) (fun _ => 1)
        (fun z => ΨB (d := d) Fs y z (a ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩)) (by
          intro z _
          unfold ΨB
          split_ifs
          · exact CDle_mono (CDle_X _) (Nat.zero_le _)
          · exact CDle_C _ (linF_deg _ _ _))
      refine CDle_mono this ?_
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_coe]
      exact card_sdiff_le_k _ _
    · exact CDle_zero _
  simpa using CDle_mul h0 h1

lemma Gsys_homog {n k d L : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ L * d ^ (k - 1)) (Φ : Instance n k d)
    (Fs Fa Fb : Finset (Fin n)) (y : Fin n) (sets : Fin L → Finset (Fin n))
    (hsets : ∀ ℓ, (sets ℓ).card ≤ k - 1) (s : ℕ) (i : GIdx k d L Fa Fb y sets s) :
    ∃ e ≤ L * d ^ (k - 1), (Gsys Φ Fs Fa Fb y sets s i).IsHomogeneous e := by
  classical
  rcases i with ρ | ⟨⟨τ, hτ, hs⟩, ch⟩
  · refine ⟨1, hN, ?_⟩
    simp only [Gsys]
    apply IsHomogeneous.sum
    intro b _
    exact (isHomogeneous_X _ _).C_mul _
  · let δr : ∀ ℓ, RowIdx n k d Fb (sets ℓ) → ℕ := fun ℓ row =>
      ∑ z : ↥(row.1.1.val \ sets ℓ), (if (z : Fin n) = y then 1 else 0)
    refine ⟨∑ ℓ, ∑ i, δr ℓ ((ch ℓ).1 i), ?_, ?_⟩
    · calc ∑ ℓ, ∑ i, δr ℓ ((ch ℓ).1 i) ≤ ∑ ℓ : Fin L, ((τ ℓ : Fin _) : ℕ) := by
            apply Finset.sum_le_sum
            intro ℓ _
            calc ∑ i, δr ℓ ((ch ℓ).1 i) ≤ ∑ _i : Fin (τ ℓ), 1 :=
                  Finset.sum_le_sum (fun i _ => sum_ind_le_one _ _ _)
              _ = τ ℓ := by simp
        _ ≤ ∑ _ℓ : Fin L, d ^ (k - 1) := by
            apply Finset.sum_le_sum
            intro ℓ _
            exact (hτ ℓ).trans (Nat.pow_le_pow_right hd (hsets ℓ))
        _ = L * d ^ (k - 1) := by simp
    · simp only [Gsys]
      apply IsHomogeneous.prod
      intro ℓ _
      apply det_isHomogeneous
      intro i j
      exact SM_homog Φ Fb (sets ℓ) (ΨB Fs y) (fun z => if z = y then 1 else 0)
        (fun z j => ΨB_homog Fs y z j) _ _

lemma Gsys_CD {n k d L : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ L * d ^ (k - 1)) (Φ : Instance n k d)
    (Fs Fa Fb : Finset (Fin n)) (y : Fin n) (sets : Fin L → Finset (Fin n))
    (hsets : ∀ ℓ, (sets ℓ).card ≤ k - 1) (s : ℕ) (i : GIdx k d L Fa Fb y sets s) :
    CDle (k * (L * d ^ (k - 1))) (Gsys Φ Fs Fa Fb y sets s i) := by
  classical
  rcases i with ρ | ⟨⟨τ, hτ, hs⟩, ch⟩
  · simp only [Gsys]
    apply CDle_sum
    intro b _
    have := CDle_mul (CDle_C (σ := Fin d) _ (SMA_deg Φ Fs Fa {y} ρ b)) (CDle_X (κ := AmplitudeIndex d Fs) (R := ℂ)
      (b ⟨y, Finset.mem_singleton_self y⟩))
    refine CDle_mono this ?_
    simpa using Nat.le_mul_of_pos_right k hN
  · simp only [Gsys]
    have := CDle_prod Finset.univ (fun ℓ => (τ ℓ : ℕ) * k) _ (fun ℓ _ =>
      CDle_det ((SM Φ Fb (sets ℓ) (ΨB Fs y)).submatrix (ch ℓ).1 (ch ℓ).2)
        (fun i j => SMB_CD Φ Fs Fb (sets ℓ) y _ _))
    refine CDle_mono this ?_
    rw [← Finset.sum_mul, mul_comm]
    apply Nat.mul_le_mul_left
    calc ∑ ℓ : Fin L, ((τ ℓ : Fin _) : ℕ) ≤ ∑ _ℓ : Fin L, d ^ (k - 1) := by
          apply Finset.sum_le_sum
          intro ℓ _
          exact (hτ ℓ).trans (Nat.pow_le_pow_right hd (hsets ℓ))
      _ = L * d ^ (k - 1) := by simp

end AG

-- ===== part F =====

open DenseProdQSAT.Testing MvPolynomial

namespace AG

/-- sum of squared moduli of a finite family, as a polynomial (valid at real points) -/
noncomputable def sos {κ ι : Type} [Fintype ι] (Q : ι → MvPolynomial κ ℂ) : MvPolynomial κ ℂ :=
  ∑ b, Q b * map (starRingEnd ℂ) (Q b)

lemma eval_map_conj {κ : Type} (x : κ → ℂ) (hx : ∀ a, (starRingEnd ℂ) (x a) = x a)
    (f : MvPolynomial κ ℂ) : eval x (map (starRingEnd ℂ) f) = (starRingEnd ℂ) (eval x f) := by
  rw [eval_map, eval, coe_eval₂Hom, eval₂_comp_left]
  congr 1
  funext a
  simp [hx a]

lemma eval_sos_eq_zero {κ ι : Type} [Fintype ι] (Q : ι → MvPolynomial κ ℂ) (x : κ → ℂ)
    (hx : ∀ a, (starRingEnd ℂ) (x a) = x a) :
    eval x (sos Q) = 0 ↔ ∀ b, eval x (Q b) = 0 := by
  simp only [sos, map_sum, map_mul, eval_map_conj x hx, Complex.mul_conj]
  rw [← Complex.ofReal_sum, Complex.ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg (fun b _ => Complex.normSq_nonneg _)]
  simp

lemma sos_deg {κ ι : Type} [Fintype ι] (Q : ι → MvPolynomial κ ℂ) (D : ℕ)
    (h : ∀ b, (Q b).totalDegree ≤ D) : (sos Q).totalDegree ≤ 2 * D := by
  unfold sos
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le (fun b _ => ?_))
  refine (totalDegree_mul _ _).trans ?_
  have := totalDegree_le_of_support_subset (support_map_subset (starRingEnd ℂ) (Q b))
  have := h b
  omega

lemma pc_real {n d : ℕ} (Fs : Finset (Fin n)) (ψ : States n d) (a : AmplitudeIndex d Fs) :
    (starRingEnd ℂ) (pc Fs ψ a) = pc Fs ψ a := by
  simp [pc]

/-- elimination + SOS: one polynomial deciding the existence of a nonzero `v`. -/
lemma elim_poly {n k d L : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ L * d ^ (k - 1))
    (D : ℕ → ℕ)
    (hD : ∀ (κ ι : Type) [Fintype ι] (N e : ℕ)
        (G : ι → MvPolynomial (Fin d) (MvPolynomial κ ℂ)),
        (∀ i, ∃ n ≤ N, (G i).IsHomogeneous n) →
        (∀ i m, ((G i).coeff m).totalDegree ≤ e) →
        ∃ (s : ℕ) (Q : Fin s → MvPolynomial κ ℂ),
          (∀ b, (Q b).totalDegree ≤ D N * e) ∧
          ∀ p : κ → ℂ,
            ((∃ v : Fin d → ℂ, v ≠ 0 ∧
                ∀ i, MvPolynomial.eval v (MvPolynomial.map (MvPolynomial.eval p) (G i)) = 0) ↔
              ∀ b, MvPolynomial.eval p (Q b) = 0))
    (Φ : Instance n k d) (Fs Fa Fb : Finset (Fin n)) (y : Fin n)
    (sets : Fin L → Finset (Fin n)) (hsets : ∀ ℓ, (sets ℓ).card ≤ k - 1) (s : ℕ)
    (hFa : Fa ⊆ Fs) (hFb : Fb ⊆ insert y Fs) :
    ∃ P : MvPolynomial (AmplitudeIndex d Fs) ℂ,
      P.totalDegree ≤ 2 * (D (L * d ^ (k - 1)) * (k * (L * d ^ (k - 1)))) ∧
      ∀ ψ : States n d, (eval (pc Fs ψ) P = 0 ↔ ∃ v : Fin d → ℂ, v ≠ 0 ∧
        (fun a : Config d ({y} : Finset (Fin n)) => v (a ⟨y, Finset.mem_singleton_self y⟩)) ∈
          ExtensionSpace Φ Fa {y} ψ ∧
        wrank Φ Fb sets (Function.update ψ y v) < s) := by
  classical
  obtain ⟨s', Q, hQdeg, hQ⟩ := hD (AmplitudeIndex d Fs) (GIdx k d L Fa Fb y sets s)
    (L * d ^ (k - 1)) (k * (L * d ^ (k - 1))) (Gsys Φ Fs Fa Fb y sets s)
    (Gsys_homog hd hN Φ Fs Fa Fb y sets hsets s)
    (fun i => Gsys_CD hd hN Φ Fs Fa Fb y sets hsets s i)
  refine ⟨sos Q, sos_deg Q _ hQdeg, fun ψ => ?_⟩
  rw [eval_sos_eq_zero Q _ (pc_real Fs ψ), ← hQ]
  apply exists_congr
  intro v
  apply and_congr_right
  intro _
  exact Gsys_sem hd Φ Fs Fa Fb y sets hsets s hFa hFb ψ v

/-- A-side: one polynomial deciding `rank < r` for the kernel matrix. -/
lemma rank_poly {n k d : ℕ} (Φ : Instance n k d) (Fs Fa X : Finset (Fin n)) (hFa : Fa ⊆ Fs)
    (r : ℕ) :
    ∃ P : MvPolynomial (AmplitudeIndex d Fs) ℂ, P.totalDegree ≤ 2 * (r * k) ∧
      ∀ ψ : States n d, (eval (pc Fs ψ) P = 0 ↔ (KM Φ Fa X ψ).rank < r) := by
  classical
  refine ⟨sos (fun IJ : (Fin r → RowIdx n k d Fa X) × (Fin r → Config d X) =>
    ((SM Φ Fa X (ΨA (d := d) Fs)).submatrix IJ.1 IJ.2).det), ?_, ?_⟩
  · apply sos_deg
    intro IJ
    have h := det_isHomogeneous ((SM Φ Fa X (ΨA (d := d) Fs)).submatrix IJ.1 IJ.2)
      (fun i => ∑ z : ↥((IJ.1 i).1.1.val \ X), (fun _ => 1) (z : Fin n))
      (fun i j => SM_homog Φ Fa X (ΨA (d := d) Fs) (fun _ => 1)
        (fun z j => linF_homog Fs z j) _ _)
    refine h.totalDegree_le.trans ?_
    calc ∑ i, ∑ z : ↥((IJ.1 i).1.1.val \ X), (fun _ => 1) (z : Fin n)
        ≤ ∑ _i : Fin r, k := by
          apply Finset.sum_le_sum
          intro i _
          simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
            Fintype.card_coe]
          exact card_sdiff_le_k _ _
      _ = r * k := by simp
  · intro ψ
    rw [eval_sos_eq_zero _ _ (pc_real Fs ψ), rank_lt_iff_minors]
    simp only [Prod.forall]
    apply forall_congr'; intro I; apply forall_congr'; intro J
    rw [eval, RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map]
    rw [show (SM Φ Fa X (ΨA (d := d) Fs)).map (eval₂Hom (RingHom.id ℂ) (pc Fs ψ)) =
      (SM Φ Fa X (ΨA (d := d) Fs)).map (eval (pc Fs ψ)) from rfl, SMA_eval Φ Fs Fa X hFa ψ]

end AG

-- ===== part G =====

open DenseProdQSAT.Testing MvPolynomial

namespace AG

lemma unit_ne_zero {d : ℕ} (v : Fin d → ℂ) (h : UnitState v) : v ≠ 0 := by
  rintro rfl
  simp [UnitState] at h

lemma normalize {d : ℕ} (v : Fin d → ℂ) (hv : v ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ UnitState (c • v) := by
  set S := ∑ j, Complex.normSq (v j) with hS
  have hSpos : 0 < S := by
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    have h1 : 0 < Complex.normSq (v j) := Complex.normSq_pos.mpr hj
    have h2 : Complex.normSq (v j) ≤ S :=
      Finset.single_le_sum (f := fun j => Complex.normSq (v j))
        (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
    linarith
  refine ⟨((Real.sqrt S)⁻¹ : ℝ), ?_, ?_⟩
  · have : (Real.sqrt S)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hSpos).ne'
    exact_mod_cast this
  · unfold UnitState
    simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal]
    rw [← Finset.mul_sum, ← hS]
    have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hSpos.le
    have hne : Real.sqrt S ≠ 0 := (Real.sqrt_pos.mpr hSpos).ne'
    field_simp
    linarith

lemma wrank_update_smul {n k d L : ℕ} (Φ : Instance n k d) (F : Finset (Fin n))
    (sets : Fin L → Finset (Fin n)) (ψ : States n d) (y : Fin n) (hy : ∀ ℓ, y ∉ sets ℓ)
    (w : Fin d → ℂ) (c : ℂ) (hc : c ≠ 0) :
    wrank Φ F sets (Function.update ψ y (c • w)) = wrank Φ F sets (Function.update ψ y w) := by
  unfold wrank
  refine Finset.sum_congr rfl (fun ℓ _ => ?_)
  rw [rank_update_smul Φ F (sets ℓ) ψ y (hy ℓ) w c hc]

lemma bad_iff {n k d L : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hL : 1 ≤ L) (Φ : Instance n k d)
    (Q : CollectionFamily n k L) (Ft : List (Fin n)) (ψ : States n d) (y : Fin n) (θ : ℝ) :
    (∃ v, Compatible Φ Ft ψ y v ∧ ApproxDrop Φ Q Ft ψ y v < θ * (n : ℝ) ^ (k - 1)) ↔
      ∃ v : Fin d → ℂ, v ≠ 0 ∧
        (fun a : Config d ({y} : Finset (Fin n)) => v (a ⟨y, Finset.mem_singleton_self y⟩)) ∈
          ExtensionSpace Φ Ft.toFinset {y} ψ ∧
        wrank Φ (Ft ++ [y]).toFinset (Q (Ft ++ [y])).sets (Function.update ψ y v) <
          thr (θ * L * (d : ℝ) ^ (k - 1) / Real.exp d)
            (cnt (Q Ft).sets * d ^ (k - 1)) (cnt (Q (Ft ++ [y])).sets * d ^ (k - 1))
            (wrank Φ Ft.toFinset (Q Ft).sets ψ) := by
  constructor
  · rintro ⟨v, ⟨hu, hext⟩, hdrop⟩
    exact ⟨v, unit_ne_zero v hu, hext, (drop_lt_iff hn hd hL Φ Q Ft ψ y v θ).mp hdrop⟩
  · rintro ⟨v, hv, hext, hw⟩
    obtain ⟨c, hc, hu⟩ := normalize v hv
    have hy : ∀ ℓ, y ∉ (Q (Ft ++ [y])).sets ℓ := by
      intro ℓ hyl
      have := (Q (Ft ++ [y])).outside ℓ hyl
      simp at this
    refine ⟨c • v, ⟨hu, ?_⟩, ?_⟩
    · have := Submodule.smul_mem _ c hext
      convert this using 1
      funext a
      rfl
    · rw [drop_lt_iff hn hd hL Φ Q Ft ψ y (c • v) θ,
        wrank_update_smul Φ _ _ ψ y hy v c hc]
      exact hw

lemma mem_ABS_iff {n k d L : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hL : 1 ≤ L) (Φ : Instance n k d)
    (Q : CollectionFamily n k L) (F : List (Fin n)) (ψ : States n d) (i : ℕ) (y : Fin n)
    (hy : y ∉ F.toFinset) :
    y ∈ ApproxBadSet Φ Q F ψ i ↔ ∀ t ≤ F.length, ¬ ∃ v : Fin d → ℂ, v ≠ 0 ∧
        (fun a : Config d ({y} : Finset (Fin n)) => v (a ⟨y, Finset.mem_singleton_self y⟩)) ∈
          ExtensionSpace Φ (F.take t).toFinset {y} ψ ∧
        wrank Φ (F.take t ++ [y]).toFinset (Q (F.take t ++ [y])).sets (Function.update ψ y v) <
          thr ((3 * Tau i / 4) * L * (d : ℝ) ^ (k - 1) / Real.exp d)
            (cnt (Q (F.take t)).sets * d ^ (k - 1))
            (cnt (Q (F.take t ++ [y])).sets * d ^ (k - 1))
            (wrank Φ (F.take t).toFinset (Q (F.take t)).sets ψ) := by
  classical
  unfold ApproxBadSet
  rw [Finset.mem_filter]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hy, not_false_eq_true]
  apply forall_congr'; intro t; apply forall_congr'; intro _
  rw [← bad_iff hn hd hL Φ Q (F.take t) ψ y (3 * Tau i / 4)]
  push Not
  rfl

lemma rank_le_pow {n k d : ℕ} (Φ : Instance n k d) (F X : Finset (Fin n)) (ψ : States n d) :
    (KM Φ F X ψ).rank ≤ d ^ X.card := by
  have := Matrix.rank_le_card_width (KM Φ F X ψ)
  simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using this

lemma wrank_le {n k d L : ℕ} (hd : 1 ≤ d) (Φ : Instance n k d) (F : Finset (Fin n))
    (sets : Fin L → Finset (Fin n)) (hsets : ∀ ℓ, (sets ℓ).card ≤ k - 1) (ψ : States n d) :
    wrank Φ F sets ψ ≤ L * d ^ (k - 1) := by
  unfold wrank
  calc (∑ ℓ, if (sets ℓ).Nonempty then
        d ^ (k - 1 - (sets ℓ).card) * (KM Φ F (sets ℓ) ψ).rank else 0)
      ≤ ∑ _ℓ : Fin L, d ^ (k - 1) := by
        apply Finset.sum_le_sum
        intro ℓ _
        split_ifs
        · calc d ^ (k - 1 - (sets ℓ).card) * (KM Φ F (sets ℓ) ψ).rank
              ≤ d ^ (k - 1 - (sets ℓ).card) * d ^ (sets ℓ).card :=
                Nat.mul_le_mul_left _ (rank_le_pow Φ F (sets ℓ) ψ)
            _ = d ^ (k - 1) := by rw [← pow_add]; congr 1; have := hsets ℓ; omega
        · exact Nat.zero_le _
    _ = L * d ^ (k - 1) := by simp

end AG

-- ===== part H =====

open DenseProdQSAT.Testing MvPolynomial

namespace AG

lemma not_mem_ABS {n k d L : ℕ} (Φ : Instance n k d) (Q : CollectionFamily n k L)
    (F : List (Fin n)) (ψ : States n d) (i : ℕ) (y : Fin n) (hy : y ∈ F.toFinset) :
    y ∉ ApproxBadSet Φ Q F ψ i := by
  classical
  intro h
  unfold ApproxBadSet at h
  rw [Finset.mem_filter] at h
  exact (Finset.mem_sdiff.mp h.1).2 hy

lemma determ {n k d L m : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hL : 1 ≤ L) (Φ : Instance n k d)
    (Q : CollectionFamily n k L) (F : List (Fin n)) (i : ℕ) (z : Fin m → Fin n)
    (PA : Fin (F.length + 1) × Fin L × Fin (d ^ (k - 1) + 1) →
      MvPolynomial (AmplitudeIndex d F.toFinset) ℂ)
    (hPA : ∀ x ψ, eval (pc F.toFinset ψ) (PA x) = 0 ↔
      (KM Φ (F.take x.1).toFinset ((Q (F.take x.1)).sets x.2.1) ψ).rank < x.2.2)
    (PB : Fin m × Fin (F.length + 1) × Fin (L * d ^ (k - 1) + 1) →
      MvPolynomial (AmplitudeIndex d F.toFinset) ℂ)
    (hPB : ∀ x ψ, eval (pc F.toFinset ψ) (PB x) = 0 ↔ ∃ v : Fin d → ℂ, v ≠ 0 ∧
        (fun a : Config d ({z x.1} : Finset (Fin n)) =>
          v (a ⟨z x.1, Finset.mem_singleton_self _⟩)) ∈
          ExtensionSpace Φ (F.take x.2.1).toFinset {z x.1} ψ ∧
        wrank Φ (F.take x.2.1 ++ [z x.1]).toFinset (Q (F.take x.2.1 ++ [z x.1])).sets
            (Function.update ψ (z x.1) v) <
          thr ((3 * Tau i / 4) * L * (d : ℝ) ^ (k - 1) / Real.exp d)
            (cnt (Q (F.take x.2.1)).sets * d ^ (k - 1))
            (cnt (Q (F.take x.2.1 ++ [z x.1])).sets * d ^ (k - 1)) x.2.2)
    (ψ1 ψ2 : States n d)
    (hA : ∀ x, eval (pc F.toFinset ψ1) (PA x) = 0 ↔ eval (pc F.toFinset ψ2) (PA x) = 0)
    (hB : ∀ x, eval (pc F.toFinset ψ1) (PB x) = 0 ↔ eval (pc F.toFinset ψ2) (PB x) = 0)
    (j : Fin m) : z j ∈ ApproxBadSet Φ Q F ψ1 i ↔ z j ∈ ApproxBadSet Φ Q F ψ2 i := by
  by_cases hy : z j ∈ F.toFinset
  · simp [not_mem_ABS Φ Q F _ i _ hy]
  rw [mem_ABS_iff hn hd hL Φ Q F ψ1 i _ hy, mem_ABS_iff hn hd hL Φ Q F ψ2 i _ hy]
  apply forall_congr'; intro t; apply forall_congr'; intro ht
  have hwA : wrank Φ (F.take t).toFinset (Q (F.take t)).sets ψ1 =
      wrank Φ (F.take t).toFinset (Q (F.take t)).sets ψ2 := by
    unfold wrank
    refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    by_cases hne : ((Q (F.take t)).sets ℓ).Nonempty
    · have hc := (Q (F.take t)).small ℓ
      set r1 := (KM Φ (F.take t).toFinset ((Q (F.take t)).sets ℓ) ψ1).rank with hr1
      set r2 := (KM Φ (F.take t).toFinset ((Q (F.take t)).sets ℓ) ψ2).rank with hr2
      have b1 : r1 ≤ d ^ (k - 1) :=
        (rank_le_pow Φ (F.take t).toFinset ((Q (F.take t)).sets ℓ) ψ1).trans
          (Nat.pow_le_pow_right hd hc)
      have b2 : r2 ≤ d ^ (k - 1) :=
        (rank_le_pow Φ (F.take t).toFinset ((Q (F.take t)).sets ℓ) ψ2).trans
          (Nat.pow_le_pow_right hd hc)
      have e1 : r1 < r1 ↔ r2 < r1 := by
        have := hA (⟨t, by omega⟩, ℓ, ⟨r1, Nat.lt_succ_of_le b1⟩)
        rw [hPA, hPA] at this
        exact this
      have e2 : r1 < r2 ↔ r2 < r2 := by
        have := hA (⟨t, by omega⟩, ℓ, ⟨r2, Nat.lt_succ_of_le b2⟩)
        rw [hPA, hPA] at this
        exact this
      have hrank : r1 = r2 := by omega
      rw [if_pos hne, if_pos hne, hrank]
    · rw [if_neg hne, if_neg hne]
  have hc := wrank_le hd Φ (F.take t).toFinset (Q (F.take t)).sets (Q (F.take t)).small ψ1
  have h3 := hB (j, ⟨t, by omega⟩, ⟨_, Nat.lt_succ_of_le hc⟩)
  rw [hPB, hPB] at h3
  rw [← hwA]
  exact not_congr h3

lemma take_sub {n : ℕ} (F : List (Fin n)) (t : ℕ) : (F.take t).toFinset ⊆ F.toFinset := by
  intro a ha
  simp only [List.mem_toFinset] at ha ⊢
  exact List.mem_of_mem_take ha

lemma take_app_sub {n : ℕ} (F : List (Fin n)) (t : ℕ) (y : Fin n) :
    (F.take t ++ [y]).toFinset ⊆ insert y F.toFinset := by
  intro a ha
  simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert] at ha ⊢
  rcases ha with h | h
  · exact Or.inr (List.mem_of_mem_take h)
  · exact Or.inl h

lemma trace_card_le {n k d L m : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (hd : 1 ≤ d) (hL : 1 ≤ L)
    (D : ℕ → ℕ)
    (hD : ∀ (κ ι : Type) [Fintype ι] (N e : ℕ)
        (G : ι → MvPolynomial (Fin d) (MvPolynomial κ ℂ)),
        (∀ i, ∃ n ≤ N, (G i).IsHomogeneous n) →
        (∀ i m, ((G i).coeff m).totalDegree ≤ e) →
        ∃ (s : ℕ) (Q : Fin s → MvPolynomial κ ℂ),
          (∀ b, (Q b).totalDegree ≤ D N * e) ∧
          ∀ p : κ → ℂ,
            ((∃ v : Fin d → ℂ, v ≠ 0 ∧
                ∀ i, MvPolynomial.eval v (MvPolynomial.map (MvPolynomial.eval p) (G i)) = 0) ↔
              ∀ b, MvPolynomial.eval p (Q b) = 0))
    (Φ : Instance n k d) (Q : CollectionFamily n k L) (F : List (Fin n)) (hF : F.Nodup)
    (i : ℕ) (z : Fin m → Fin n) :
    (TracePatterns (ApproxRanges Φ Q F i) z).card ≤
      (((F.length + 1) * L * (d ^ (k - 1) + 1) +
          m * (F.length + 1) * (L * d ^ (k - 1) + 1)) *
        (2 * (k * (L * d ^ (k - 1))) * (D (L * d ^ (k - 1)) + 1)) +
          2 * d * F.length).choose (2 * d * F.length) := by
  classical
  set Fs := F.toFinset with hFs
  set T := F.length with hT
  set N := L * d ^ (k - 1) with hNdef
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (by have := Nat.one_le_pow (k - 1) d hd; omega))
  have hAex : ∀ x : Fin (T + 1) × Fin L × Fin (d ^ (k - 1) + 1),
      ∃ P : MvPolynomial (AmplitudeIndex d Fs) ℂ, P.totalDegree ≤ 2 * ((x.2.2 : ℕ) * k) ∧
        ∀ ψ : States n d, (eval (pc Fs ψ) P = 0 ↔
          (KM Φ (F.take x.1).toFinset ((Q (F.take x.1)).sets x.2.1) ψ).rank < x.2.2) :=
    fun x => rank_poly Φ Fs _ _ (take_sub F x.1) x.2.2
  choose PA hPAdeg hPA using hAex
  have hBex : ∀ x : Fin m × Fin (T + 1) × Fin (N + 1),
      ∃ P : MvPolynomial (AmplitudeIndex d Fs) ℂ,
        P.totalDegree ≤ 2 * (D N * (k * N)) ∧
        ∀ ψ : States n d, (eval (pc Fs ψ) P = 0 ↔ ∃ v : Fin d → ℂ, v ≠ 0 ∧
          (fun a : Config d ({z x.1} : Finset (Fin n)) =>
            v (a ⟨z x.1, Finset.mem_singleton_self _⟩)) ∈
            ExtensionSpace Φ (F.take x.2.1).toFinset {z x.1} ψ ∧
          wrank Φ (F.take x.2.1 ++ [z x.1]).toFinset (Q (F.take x.2.1 ++ [z x.1])).sets
              (Function.update ψ (z x.1) v) <
            thr ((3 * Tau i / 4) * L * (d : ℝ) ^ (k - 1) / Real.exp d)
              (cnt (Q (F.take x.2.1)).sets * d ^ (k - 1))
              (cnt (Q (F.take x.2.1 ++ [z x.1])).sets * d ^ (k - 1)) x.2.2) :=
    fun x => elim_poly hd hN D hD Φ Fs _ _ (z x.1) _ (Q _).small _
      (take_sub F x.2.1) (take_app_sub F x.2.1 (z x.1))
  choose PB hPBdeg hPB using hBex
  -- the combined family
  set Dg := 2 * (k * N) * (D N + 1) with hDg
  set sc := (T + 1) * L * (d ^ (k - 1) + 1) + m * (T + 1) * (N + 1) with hsc
  set r := 2 * d * T with hr
  let Idx := (Fin (T + 1) × Fin L × Fin (d ^ (k - 1) + 1)) ⊕ (Fin m × Fin (T + 1) × Fin (N + 1))
  let Pf : Idx → MvPolynomial (AmplitudeIndex d Fs) ℂ := Sum.elim PA PB
  have hcard : Fintype.card Idx = sc := by
    simp only [Idx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hsc]
    ring
  have hrc : Fintype.card (AmplitudeIndex d Fs) = r := by
    simp only [AmplitudeIndex, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
      Fintype.card_bool, hFs, List.toFinset_card_of_nodup hF, hr]
    ring
  let eI : Idx ≃ Fin sc := (Fintype.equivFin Idx).trans (finCongr hcard)
  let eV : AmplitudeIndex d Fs ≃ Fin r := (Fintype.equivFin _).trans (finCongr hrc)
  let p' : Fin sc → MvPolynomial (Fin r) ℂ := fun a => rename eV (Pf (eI.symm a))
  have hdeg : ∀ a, (p' a).totalDegree ≤ Dg := by
    intro a
    refine (totalDegree_rename_le _ _).trans ?_
    rcases h : eI.symm a with x | x
    · simp only [Pf, Sum.elim_inl]
      refine (hPAdeg x).trans ?_
      have hx : (x.2.2 : ℕ) ≤ N := by
        have := x.2.2.2
        have : d ^ (k - 1) ≤ N := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have : 2 * ((x.2.2 : ℕ) * k) ≤ 2 * (k * N) := by nlinarith
      exact this.trans (Nat.le_mul_of_pos_right _ (by omega))
    · simp only [Pf, Sum.elim_inr]
      refine (hPBdeg x).trans ?_
      rw [hDg]
      nlinarith
  have hZ := DenseProdQSAT.Testing.zero_pattern_count (K := ℂ) r sc Dg p' hdeg
  let zp : States n d → (Fin sc → Prop) :=
    fun ψ a => eval (pc Fs ψ ∘ eV.symm) (p' a) = 0
  have hzp : ∀ ψ x, zp ψ (eI x) ↔ eval (pc Fs ψ) (Pf x) = 0 := by
    intro ψ x
    simp only [zp, p', eval_rename, Equiv.symm_apply_apply]
    rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  have key : ∀ ψ1 ψ2, zp ψ1 = zp ψ2 → ∀ j,
      (z j ∈ ApproxBadSet Φ Q F ψ1 i ↔ z j ∈ ApproxBadSet Φ Q F ψ2 i) := by
    intro ψ1 ψ2 h j
    apply determ hn hd hL Φ Q F i z PA hPA PB hPB ψ1 ψ2 _ _ j
    · intro x
      have := Iff.of_eq (congrFun h (eI (Sum.inl x)))
      rwa [hzp, hzp] at this
    · intro x
      have := Iff.of_eq (congrFun h (eI (Sum.inr x)))
      rwa [hzp, hzp] at this
  let g : (Fin m → Bool) → (Fin sc → Prop) := fun b =>
    if h : ∃ ψ : States n d, ∀ j, b j = decide (z j ∈ ApproxBadSet Φ Q F ψ i)
    then zp (Classical.choose h) else fun _ => False
  have hmem : ∀ b ∈ TracePatterns (ApproxRanges Φ Q F i) z,
      ∃ ψ : States n d, ∀ j, b j = decide (z j ∈ ApproxBadSet Φ Q F ψ i) := by
    intro b hb
    unfold TracePatterns at hb
    rw [Finset.mem_filter] at hb
    obtain ⟨R, ⟨ψ, _, rfl⟩, hR⟩ := hb.2
    refine ⟨ψ, fun j => ?_⟩
    rw [hR j]
  have hmaps : ∀ b ∈ (TracePatterns (ApproxRanges Φ Q F i) z : Set (Fin m → Bool)),
      g b ∈ Set.range (fun x : Fin r → ℂ => fun a : Fin sc => eval x (p' a) = 0) := by
    intro b hb
    have h := hmem b hb
    simp only [g, dif_pos h]
    exact ⟨_, rfl⟩
  have hinj : Set.InjOn g (TracePatterns (ApproxRanges Φ Q F i) z : Set (Fin m → Bool)) := by
    intro b1 hb1 b2 hb2 heq
    have h1 := hmem b1 hb1
    have h2 := hmem b2 hb2
    simp only [g, dif_pos h1, dif_pos h2] at heq
    have k12 := key _ _ heq
    funext j
    rw [Classical.choose_spec h1 j, Classical.choose_spec h2 j]
    exact decide_eq_decide.mpr (k12 j)
  calc (TracePatterns (ApproxRanges Φ Q F i) z).card
      = (TracePatterns (ApproxRanges Φ Q F i) z : Set (Fin m → Bool)).ncard :=
        (Set.ncard_coe_finset _).symm
    _ ≤ (Set.range (fun x : Fin r → ℂ => fun a : Fin sc => eval x (p' a) = 0)).ncard :=
        Set.ncard_le_ncard_of_injOn g hmaps hinj (Set.toFinite _)
    _ ≤ (sc * Dg + r).choose r := hZ

end AG

open AG in
theorem solution (k d : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ E : ℕ, 1 ≤ E ∧ ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∀ (n L : ℕ), 1 ≤ n → 1 ≤ L → ∀ (Φ : Instance n k d)
      (Q : CollectionFamily n k L) (i : ℕ), i ∈ Finset.Icc 1 (ScaleCount ε) →
      ∀ (F : List (Fin n)), F.Nodup →
        (F.length : ℝ) ≤ 4 * Real.exp d / Tau (ScaleCount ε) →
      ∀ (m : ℕ), 1 ≤ m →
        (Growth (ApproxRanges Φ Q F i) m : ℝ) ≤
          (C * ((L * d ^ (k - 1) : ℕ) : ℝ) ^ E * m) ^ (2 * d * F.length) := by
  obtain ⟨D, hDb, hD⟩ := DenseProdQSAT.Testing.homogeneous_common_root_param d
  refine ⟨60 * k * 6 ^ (2 ^ (d + 1)), ?_, 2 ^ (d + 1) + 2, by have := Nat.one_le_two_pow (n := d + 1); omega, ?_⟩
  · have : (1 : ℝ) ≤ 6 ^ (2 ^ (d + 1)) := one_le_pow₀ (by norm_num)
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  intro ε _ _ n L hn hL Φ Q i _ F hF _ m hm
  classical
  have hG : Growth (ApproxRanges Φ Q F i) m ≤
      (((F.length + 1) * L * (d ^ (k - 1) + 1) +
          m * (F.length + 1) * (L * d ^ (k - 1) + 1)) *
        (2 * (k * (L * d ^ (k - 1))) * (D (L * d ^ (k - 1)) + 1)) +
          2 * d * F.length).choose (2 * d * F.length) := by
    unfold Growth
    apply Finset.sup_le
    intro z _
    exact trace_card_le hk hn hd hL D hD Φ Q F hF i z
  calc (Growth (ApproxRanges Φ Q F i) m : ℝ) ≤ _ := by exact_mod_cast hG
    _ ≤ _ := final_arith k d L m F.length (D (L * d ^ (k - 1))) hk hd hL hm (hDb _)

