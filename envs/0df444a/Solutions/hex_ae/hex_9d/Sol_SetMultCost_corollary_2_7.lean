-- Prove2me | solution 1 for SetMultCost.corollary_2_7
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:25:17.21206+00:00
-- url     : https://prove2.me/submissions/6afef1dc-8611-4de3-8665-c14b4fbee817

import Mathlib
import Definitions.hex_8d.hex_49.Def_SetMultCost_imm
import Definitions.hex_03.hex_67.Def_SetMultCost_relrk
import Definitions.hex_d7.hex_ab.Def_SetMultCost_projection
import Definitions.hex_16.hex_7a.Def_SetMultCost_Circuit
import Definitions.hex_92.hex_95.Def_SetMultCost_Circuit_HasProductDepthLE
import Definitions.hex_92.hex_55.Def_SetMultCost_Circuit_IsSetMultilinear
import Definitions.hex_82.hex_29.Def_SetMultCost_IsSetMultilinearOn
import Definitions.hex_4c.hex_8f.Def_SetMultCost_IsBalanced
import Theorems.hex_9d.hex_76.Thm_SetMultCost_proposition_2_6

section
namespace SetMultCost.Dev.C27
open MvPolynomial SetMultCost

section WH
variable {σ τ ι F : Type*} [DecidableEq ι] [CommRing F]

noncomputable def wt (part : σ → ι) : σ → (ι →₀ ℕ) := fun x => Finsupp.single (part x) 1

theorem weight_apply (part : σ → ι) (m : σ →₀ ℕ) (i : ι) :
    (Finsupp.weight (wt part) m) i = m.sum fun x e => if part x = i then e else 0 := by
  simp only [Finsupp.weight, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_apply, wt]
  rw [Finsupp.sum, Finsupp.sum, Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Finsupp.single_apply]

theorem smo_iff (part : σ → ι) (T : Finset ι) (Q : MvPolynomial σ F) :
    IsSetMultilinearOn part T Q ↔ IsWeightedHomogeneous (wt part) Q (∑ i ∈ T, Finsupp.single i 1) := by
  unfold IsSetMultilinearOn IsWeightedHomogeneous
  constructor
  · intro h m hm
    ext j
    rw [weight_apply, Finsupp.finset_sum_apply]
    simp only [Finsupp.single_apply]
    rw [h m (mem_support_iff.2 hm) j]
    simp [Finset.sum_ite_eq]
  · intro h m hm j
    have := h (mem_support_iff.1 hm)
    have h2 := congrArg (fun f => f j) this
    simp only [weight_apply, Finsupp.finset_sum_apply, Finsupp.single_apply] at h2
    rw [h2]
    simp [Finset.sum_ite_eq]

theorem wh_projection {part : σ → ι} {part' : τ → ι} {ρ : σ → Option τ}
    (hρ : IsPartPreserving part part' ρ) {Q : MvPolynomial σ F} {W : ι →₀ ℕ}
    (hQ : IsWeightedHomogeneous (wt part) Q W) :
    IsWeightedHomogeneous (wt part') (projection F ρ Q) W := by
  classical
  rw [Q.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun m hm => ?_
  rw [projection, aeval_monomial]
  have hw : Finsupp.weight (wt part) m = W := hQ (mem_support_iff.1 hm)
  rw [← hw]
  refine IsWeightedHomogeneous.C_mul ?_ _
  rw [Finsupp.prod]
  have : Finsupp.weight (wt part) m = ∑ x ∈ m.support, m x • wt part x := by
    simp [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [this]
  refine IsWeightedHomogeneous.prod _ _ _ fun x hx => ?_
  have hx0 : m x ≠ 0 := Finsupp.mem_support_iff.1 hx
  cases h : ρ x with
  | none =>
    simp only [h]
    rw [zero_pow hx0]
    exact isWeightedHomogeneous_zero F _ _
  | some y =>
    simp only [h]
    have := (isWeightedHomogeneous_X (R := F) (wt part') y).pow (m x)
    have hy : wt part' y = wt part x := by simp [wt, hρ x y h]
    rwa [hy] at this
end WH

section IMM
variable {σ ι F : Type*} [DecidableEq ι] [CommRing F]

theorem wh_prod_ofFn (w : σ → ι →₀ ℕ) {m : ℕ} :
    ∀ {d' : ℕ} (M : Fin d' → Matrix (Fin m) (Fin m) (MvPolynomial σ F)) (W : Fin d' → ι →₀ ℕ),
    (∀ i a b, IsWeightedHomogeneous w (M i a b) (W i)) →
    ∀ a b, IsWeightedHomogeneous w ((List.ofFn M).prod a b) (∑ i, W i) := by
  intro d'
  induction d' with
  | zero =>
    intro M W h a b
    simp only [List.ofFn_zero, List.prod_nil, Matrix.one_apply, Finset.univ_eq_empty,
      Finset.sum_empty]
    split_ifs
    · exact isWeightedHomogeneous_one F w
    · exact isWeightedHomogeneous_zero F w 0
  | succ d' ih =>
    intro M W h a b
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply, Fin.sum_univ_succ]
    refine IsWeightedHomogeneous.sum _ _ _ fun c _ => ?_
    exact (h 0 a c).mul (ih (fun i => M i.succ) (fun i => W i.succ) (fun i => h i.succ) c b)

theorem imm_wh (n d : ℕ) :
    IsWeightedHomogeneous (wt (Prod.fst : IMMVar n d → Fin d)) (imm F n d) (∑ i : Fin d, Finsupp.single i 1) := by
  unfold imm
  split_ifs with hn
  · exact wh_prod_ofFn (wt (Prod.fst : IMMVar n d → Fin d)) _ (fun i => Finsupp.single i 1)
      (fun i a b => by simpa [wt] using isWeightedHomogeneous_X (R := F) (wt (Prod.fst : IMMVar n d → Fin d)) (i, a, b)) _ _
  · exact isWeightedHomogeneous_zero F _ _

end IMM

section Circ
variable {σ τ F : Type*} [CommRing F]

theorem nodeValue_add (Φ : Circuit σ F) (v : Fin Φ.numNodes) (cs : List (Fin Φ.numNodes))
    (h : Φ.gate v = .add cs) : Φ.nodeValue v = (cs.map Φ.nodeValue).sum := by
  rw [Circuit.nodeValue]; split <;> simp_all

theorem nodeValue_mul (Φ : Circuit σ F) (v : Fin Φ.numNodes) (cs : List (Fin Φ.numNodes))
    (h : Φ.gate v = .mul cs) : Φ.nodeValue v = (cs.map Φ.nodeValue).prod := by
  rw [Circuit.nodeValue]; split <;> simp_all

theorem nodeValue_var (Φ : Circuit σ F) (v : Fin Φ.numNodes) (x : σ)
    (h : Φ.gate v = .var x) : Φ.nodeValue v = MvPolynomial.X x := by
  rw [Circuit.nodeValue]; split <;> simp_all

theorem nodeValue_const (Φ : Circuit σ F) (v : Fin Φ.numNodes) (a : F)
    (h : Φ.gate v = .const a) : Φ.nodeValue v = MvPolynomial.C a := by
  rw [Circuit.nodeValue]; split <;> simp_all

noncomputable def mapGate (ρ : σ → Option τ) {N : Type*} : Gate σ F N → Gate τ F N
  | .var x => match ρ x with | some y => .var y | none => .const 0
  | .const a => .const a
  | .add cs => .add cs
  | .mul cs => .mul cs

theorem mapGate_children (ρ : σ → Option τ) {N : Type*} (g : Gate σ F N) :
    (mapGate ρ g).children = g.children := by
  cases g with
  | var x => cases hρ : ρ x <;> simp [mapGate, Gate.children, hρ]
  | _ => simp [mapGate, Gate.children]

noncomputable def mapC (ρ : σ → Option τ) (Φ : Circuit σ F) : Circuit τ F where
  numNodes := Φ.numNodes
  gate v := mapGate ρ (Φ.gate v)
  acyclic := fun v c hc => Φ.acyclic v c (by rwa [mapGate_children] at hc)
  root := Φ.root

theorem mapC_size (ρ : σ → Option τ) (Φ : Circuit σ F) : (mapC ρ Φ).size = Φ.size := by
  unfold Circuit.size
  simp only [mapC, mapGate_children]
  rfl

theorem mapC_nodeValue (ρ : σ → Option τ) (Φ : Circuit σ F) :
    ∀ v : Fin Φ.numNodes, (mapC ρ Φ).nodeValue v = projection F ρ (Φ.nodeValue v) := by
  intro v
  induction' hv : v.val using Nat.strong_induction_on with N ih generalizing v
  have hg : (mapC ρ Φ).gate v = mapGate ρ (Φ.gate v) := rfl
  cases h : Φ.gate v with
  | var x =>
    rw [h] at hg
    rw [nodeValue_var Φ v x h]
    cases hρ : ρ x with
    | some y =>
      simp only [mapGate, hρ] at hg
      rw [nodeValue_var (mapC ρ Φ) v y hg]; simp [projection, hρ]
    | none =>
      simp only [mapGate, hρ] at hg
      rw [nodeValue_const (mapC ρ Φ) v 0 hg]; simp [projection, hρ]
  | const a =>
    rw [h] at hg
    simp only [mapGate] at hg
    rw [nodeValue_const Φ v a h, nodeValue_const (mapC ρ Φ) v a hg]; simp
  | add cs =>
    rw [h] at hg
    simp only [mapGate] at hg
    rw [nodeValue_add Φ v cs h, nodeValue_add (mapC ρ Φ) v cs hg, map_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun c hc => ?_
    have hlt : c < v := Φ.acyclic v c (by simp only [h, Gate.children]; exact hc)
    exact ih c.val (hv ▸ hlt) c rfl
  | mul cs =>
    rw [h] at hg
    simp only [mapGate] at hg
    rw [nodeValue_mul Φ v cs h, nodeValue_mul (mapC ρ Φ) v cs hg, map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun c hc => ?_
    have hlt : c < v := Φ.acyclic v c (by simp only [h, Gate.children]; exact hc)
    exact ih c.val (hv ▸ hlt) c rfl


theorem mapC_depth (ρ : σ → Option τ) (Φ : Circuit σ F) (Δ : ℕ) (hΦ : Φ.HasProductDepthLE Δ) :
    (mapC ρ Φ).HasProductDepthLE Δ := by
  obtain ⟨h, hh, hb⟩ := hΦ
  refine ⟨fun v => h v, ?_, fun v => hb v⟩
  intro v
  have h0 := hh v
  simp only [Circuit.IsHeightFn] at h0 ⊢
  cases hu : Φ.gate v with
  | var x =>
    cases hρ : ρ x with
    | none =>
      have hm : (mapC ρ Φ).gate v = .const 0 := by
        show mapGate ρ (Φ.gate v) = _
        rw [hu]; simp only [mapGate, hρ] <;> rfl
      rw [hm]; trivial
    | some y =>
      have hm : (mapC ρ Φ).gate v = .var y := by
        show mapGate ρ (Φ.gate v) = _
        rw [hu]; simp only [mapGate, hρ] <;> rfl
      rw [hm]; trivial
  | const a =>
    have hm : (mapC ρ Φ).gate v = .const a := by
      show mapGate ρ (Φ.gate v) = _
      rw [hu]; rfl
    rw [hm]; trivial
  | add cs =>
    have hm : (mapC ρ Φ).gate v = .add cs := by
      show mapGate ρ (Φ.gate v) = _
      rw [hu]; rfl
    rw [hm]; rw [hu] at h0; exact h0
  | mul cs =>
    have hm : (mapC ρ Φ).gate v = .mul cs := by
      show mapGate ρ (Φ.gate v) = _
      rw [hu]; rfl
    rw [hm]; rw [hu] at h0; exact h0

theorem mapC_sm {ι : Type*} [DecidableEq ι] (part : σ → ι) (part' : τ → ι) (ρ : σ → Option τ)
    (hρ : IsPartPreserving part part' ρ) (Φ : Circuit σ F) (hΦ : Φ.IsSetMultilinear part) :
    (mapC ρ Φ).IsSetMultilinear part' := by
  intro v
  obtain ⟨T, hT⟩ := hΦ v
  refine ⟨T, ?_⟩
  rw [smo_iff] at hT ⊢
  erw [mapC_nodeValue]
  exact wh_projection hρ hT

end Circ

section Block
variable {R : Type*} [CommRing R]

/-- extension by zero of an `m × m` matrix to `n × n` -/
def extM {m n : ℕ} (q : Matrix (Fin m) (Fin m) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun a b => if h : a.1 < m ∧ b.1 < m then q ⟨a.1, h.1⟩ ⟨b.1, h.2⟩ else 0

theorem extM_mul {m n : ℕ} (hmn : m ≤ n) (p q : Matrix (Fin m) (Fin m) R) :
    (extM p : Matrix (Fin n) (Fin n) R) * extM q = extM (p * q) := by
  ext a c
  rw [Matrix.mul_apply]
  by_cases hac : a.1 < m ∧ c.1 < m
  · simp only [extM, Matrix.of_apply, dif_pos hac, Matrix.mul_apply]
    refine (Fintype.sum_of_injective (Fin.castLE hmn) (Fin.castLE_injective hmn)
      (fun b : Fin m => p ⟨a.1, hac.1⟩ b * q b ⟨c.1, hac.2⟩)
      (fun b : Fin n => (if h : a.1 < m ∧ b.1 < m then p ⟨a.1, h.1⟩ ⟨b.1, h.2⟩ else 0) *
        (if h : b.1 < m ∧ c.1 < m then q ⟨b.1, h.1⟩ ⟨c.1, h.2⟩ else 0)) ?_ ?_).symm
    · intro b hb
      have : ¬ b.1 < m := by
        intro h; exact hb ⟨⟨b.1, h⟩, Fin.ext rfl⟩
      simp [this]
    · intro b
      simp [extM, hac, b.2]
  · rw [Finset.sum_eq_zero]
    · simp only [extM, Matrix.of_apply, dif_neg hac]
    · intro b _
      by_cases h1 : a.1 < m
      · have h2 : ¬ c.1 < m := fun h => hac ⟨h1, h⟩
        simp [extM, h2]
      · simp [extM, h1]

theorem extM_list_prod {m n : ℕ} (hmn : m ≤ n) (hm : 0 < m) :
    ∀ L : List (Matrix (Fin m) (Fin m) R), L ≠ [] →
      (L.map (extM : Matrix (Fin m) (Fin m) R → Matrix (Fin n) (Fin n) R)).prod = extM L.prod := by
  intro L
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons x t ih =>
    intro _
    by_cases ht : t = []
    · subst ht; simp
    · rw [List.map_cons, List.prod_cons, ih ht, extM_mul hmn, List.prod_cons]
  

theorem aeval_matrix_prod {F : Type*} [CommRing F] [Algebra F R] {σ : Type*} {N : ℕ}
    (φ : MvPolynomial σ F →ₐ[F] R)
    (L : List (Matrix (Fin N) (Fin N) (MvPolynomial σ F))) (a b : Fin N) :
    φ (L.prod a b) =
      ((L.map fun M : Matrix (Fin N) (Fin N) (MvPolynomial σ F) => M.map φ).prod) a b := by
  have := map_list_prod
    (φ.mapMatrix : Matrix (Fin N) (Fin N) (MvPolynomial σ F) →ₐ[F] Matrix (Fin N) (Fin N) R) L
  have h2 := congrFun (congrFun this a) b
  exact h2

theorem aeval_imm_block {F : Type*} [CommRing F] [Algebra F R] {m n d : ℕ} (hmn : m ≤ n) (hm : 0 < m)
    (hd : 1 ≤ d) (g : IMMVar m d → R) (f : IMMVar n d → R)
    (hf : ∀ i a b, f (i, a, b) = if h : a.1 < m ∧ b.1 < m then g (i, ⟨a.1, h.1⟩, ⟨b.1, h.2⟩) else 0) :
    MvPolynomial.aeval f (imm F n d) = MvPolynomial.aeval g (imm F m d) := by
  unfold imm
  rw [dif_pos (by omega), dif_pos hm]
  rw [aeval_matrix_prod]
  rw [aeval_matrix_prod (MvPolynomial.aeval g)]
  have h1 : ((List.ofFn fun i : Fin d => (Matrix.of fun a b : Fin n =>
      (MvPolynomial.X (i, a, b) : MvPolynomial (IMMVar n d) F))).map
        fun M : Matrix (Fin n) (Fin n) (MvPolynomial (IMMVar n d) F) => M.map (MvPolynomial.aeval f)) =
      ((List.ofFn fun i : Fin d => (Matrix.of fun a b : Fin m =>
        (MvPolynomial.X (i, a, b) : MvPolynomial (IMMVar m d) F))).map
        fun M : Matrix (Fin m) (Fin m) (MvPolynomial (IMMVar m d) F) => M.map (MvPolynomial.aeval g)).map
        (extM : Matrix (Fin m) (Fin m) R → Matrix (Fin n) (Fin n) R) := by
    rw [List.map_map, List.map_ofFn, List.map_ofFn]
    refine List.ofFn_inj.2 (funext fun i => ?_)
    ext a b
    simp [extM, hf]
  rw [h1, extM_list_prod hmn hm]
  · simp [extM, hm]
  · simp only [ne_eq, List.map_eq_nil_iff, List.ofFn_eq_nil_iff]; omega

end Block

section Embed
variable {F : Type*} [Field F] {d : ℕ}

def embV {sz sz' : Fin d → ℕ} (hle : ∀ i, sz i ≤ sz' i) : Var d sz → Var d sz' :=
  fun x => ⟨x.1, Fin.castLE (hle x.1) x.2⟩

theorem embV_inj {sz sz' : Fin d → ℕ} (hle : ∀ i, sz i ≤ sz' i) : Function.Injective (embV hle) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  simp only [embV, Sigma.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  have := eq_of_heq h2
  simp [Fin.castLE_inj] at this
  subst this; rfl

theorem mapDomain_partialMonomial {sz sz' : Fin d → ℕ} (hle : ∀ i, sz i ≤ sz' i) (U : Finset (Fin d))
    (x : (i : U) → Fin (sz i)) :
    Finsupp.mapDomain (embV hle) (partialMonomial U x) =
      partialMonomial (sz := sz') U (fun i => Fin.castLE (hle i.1) (x i)) := by
  simp only [partialMonomial]
  rw [← Finsupp.mapDomain.addMonoidHom_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Finsupp.mapDomain_single, embV]

theorem rank_le_emb {sz sz' : Fin d → ℕ} (hle : ∀ i, sz i ≤ sz' i) (P T : Finset (Fin d))
    (Q : MvPolynomial (Var d sz) F) :
    (coeffMatrix P T Q).rank ≤ (coeffMatrix P T (rename (embV hle) Q)).rank := by
  have : coeffMatrix P T Q = (coeffMatrix P T (rename (embV hle) Q)).submatrix
      (fun r i => Fin.castLE (hle i.1) (r i)) (fun c i => Fin.castLE (hle i.1) (c i)) := by
    ext r c
    simp only [coeffMatrix, Matrix.of_apply, Matrix.submatrix_apply]
    rw [← mapDomain_partialMonomial, ← mapDomain_partialMonomial, ← Finsupp.mapDomain_add,
      coeff_rename_mapDomain _ (embV_inj hle)]
  rw [this]
  exact Matrix.rank_submatrix_le _ _ _


theorem sizeFn_le {P : Finset (Fin d)} {a m A n : ℕ} (haA : a ≤ A) (hmn : m ≤ n) (i : Fin d) :
    sizeFn P a m i ≤ sizeFn P A n i := by
  unfold sizeFn; split_ifs <;> assumption

theorem embed_exists (m n a A d : ℕ) (hm : 0 < m) (hmn : m ≤ n) (haA : a ≤ A) (hd : 1 ≤ d)
    (P : Finset (Fin d))
    (ρ0 : IMMVar m d → Option (Var d (sizeFn P a m))) :
    ∃ ρ' : IMMVar n d → Option (Var d (sizeFn P A n)),
      (IsPartPreserving Prod.fst Sigma.fst ρ0 → IsPartPreserving Prod.fst Sigma.fst ρ') ∧
      projection F ρ' (imm F n d) =
        rename (embV (sizeFn_le (P := P) haA hmn)) (projection F ρ0 (imm F m d)) := by
  have hle := sizeFn_le (P := P) haA hmn
  refine ⟨fun x => if h : x.2.1.1 < m ∧ x.2.2.1 < m then
      (ρ0 (x.1, ⟨x.2.1.1, h.1⟩, ⟨x.2.2.1, h.2⟩)).map (embV hle) else none, ?_, ?_⟩
  · intro hρ x y hxy
    by_cases h : x.2.1.1 < m ∧ x.2.2.1 < m
    · simp only [dif_pos h] at hxy
      cases h0 : ρ0 (x.1, ⟨x.2.1.1, h.1⟩, ⟨x.2.2.1, h.2⟩) with
      | none => simp [h0] at hxy
      | some z =>
        simp only [h0, Option.map_some, Option.some.injEq] at hxy
        subst hxy
        exact hρ _ _ h0
    · simp [dif_neg h] at hxy
  · unfold projection
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    refine aeval_imm_block (F := F) hmn hm hd _ _ ?_
    intro i a b
    by_cases h : a.1 < m ∧ b.1 < m
    · simp only [dif_pos h]
      cases ρ0 (i, ⟨a.1, h.1⟩, ⟨b.1, h.2⟩) <;> simp
    · simp [dif_neg h]

end Embed

theorem arith (k ℓ dP dN A n : ℕ) (α r : ℝ) (hk : 1 ≤ k) (hkn : 2 ^ k ≤ n) (hnk : n < 2 ^ (k + 1))
    (hA1 : 2 ^ ℓ ≤ A) (hA2 : A < 2 ^ (ℓ + 1)) (hαk : |α * k - ℓ| ≤ 1)
    (hr : 1 / ((2 : ℝ) ^ k) ^ (|(ℓ : ℝ) / k * dP - dN| / 2) ≤
      r / √(((2 : ℝ) ^ ℓ) ^ dP * ((2 : ℝ) ^ k) ^ dN)) :
    (2 : ℝ) ^ (-(3 * ((dP + dN : ℕ) : ℝ) / 2)) * (1 / (n : ℝ) ^ (|α * dP - dN| / 2)) ≤
      r / √((A : ℝ) ^ dP * (n : ℝ) ^ dN) := by
  set X : ℝ := ((2 : ℝ) ^ ℓ) ^ dP * ((2 : ℝ) ^ k) ^ dN with hXdef
  have hXpos : 0 < X := by positivity
  have hsX : 0 < √X := Real.sqrt_pos.2 hXpos
  have hA2' : (A : ℝ) ≤ 2 * 2 ^ ℓ := by
    have : A ≤ 2 ^ (ℓ + 1) := hA2.le
    exact_mod_cast (by rw [pow_succ] at this; linarith : A ≤ 2 * 2 ^ ℓ)
  have hn2' : (n : ℝ) ≤ 2 * 2 ^ k := by
    have : n ≤ 2 ^ (k + 1) := hnk.le
    exact_mod_cast (by rw [pow_succ] at this; linarith : n ≤ 2 * 2 ^ k)
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hnpos : (0 : ℝ) < n := by
    have : 0 < 2 ^ k := by positivity
    exact_mod_cast lt_of_lt_of_le this hkn
  have hD : (A : ℝ) ^ dP * (n : ℝ) ^ dN ≤ X * 2 ^ (dP + dN) := by
    have h1 : (A : ℝ) ^ dP ≤ (2 * 2 ^ ℓ) ^ dP := pow_le_pow_left₀ hA0 hA2' _
    have h2 : (n : ℝ) ^ dN ≤ (2 * 2 ^ k) ^ dN := pow_le_pow_left₀ hn0 hn2' _
    calc (A : ℝ) ^ dP * (n : ℝ) ^ dN ≤ (2 * 2 ^ ℓ) ^ dP * (2 * 2 ^ k) ^ dN :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = X * 2 ^ (dP + dN) := by
          rw [hXdef, mul_pow, mul_pow, pow_add]; ring
  have hden : √((A : ℝ) ^ dP * (n : ℝ) ^ dN) ≤ √X * (2 : ℝ) ^ (((dP + dN : ℕ) : ℝ) / 2) := by
    have : √(2 ^ (dP + dN) : ℝ) = (2 : ℝ) ^ (((dP + dN : ℕ) : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [← this, ← Real.sqrt_mul hXpos.le]
    exact Real.sqrt_le_sqrt hD
  have hpos : 0 < r / √X := lt_of_lt_of_le (by positivity) hr
  have hr0 : 0 < r := by
    have := mul_pos hpos hsX
    rwa [div_mul_cancel₀ _ hsX.ne'] at this
  have hdenpos : 0 < √X * (2 : ℝ) ^ (((dP + dN : ℕ) : ℝ) / 2) := by positivity
  have hApos : (0 : ℝ) < A := by
    have : 0 < 2 ^ ℓ := by positivity
    exact_mod_cast lt_of_lt_of_le this hA1
  have hDpos : 0 < √((A : ℝ) ^ dP * (n : ℝ) ^ dN) := Real.sqrt_pos.2 (by positivity)
  have step3 : r / (√X * (2 : ℝ) ^ (((dP + dN : ℕ) : ℝ) / 2)) ≤ r / √((A : ℝ) ^ dP * (n : ℝ) ^ dN) :=
    div_le_div_of_nonneg_left hr0.le hDpos hden
  have step4 : 1 / (((2 : ℝ) ^ k) ^ (|(ℓ : ℝ) / k * dP - dN| / 2) * (2 : ℝ) ^ (((dP + dN : ℕ) : ℝ) / 2)) ≤
      r / (√X * (2 : ℝ) ^ (((dP + dN : ℕ) : ℝ) / 2)) := by
    rw [← div_div, ← div_div]
    exact div_le_div_of_nonneg_right hr (by positivity)
  have key : ((2 : ℝ) ^ k) ^ (|(ℓ : ℝ) / k * dP - dN| / 2) * (2 : ℝ) ^ (((dP + dN : ℕ) : ℝ) / 2) ≤
      (2 : ℝ) ^ (3 * ((dP + dN : ℕ) : ℝ) / 2) * (n : ℝ) ^ (|α * dP - dN| / 2) := by
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    set dd : ℝ := ((dP + dN : ℕ) : ℝ) with hdd
    have hexp : (k : ℝ) * |(ℓ : ℝ) / k * dP - dN| ≤ (k : ℝ) * |α * dP - dN| + 2 * dd := by
      have e1 : (k : ℝ) * |(ℓ : ℝ) / k * dP - dN| = |(ℓ : ℝ) * dP - k * dN| := by
        rw [← abs_of_pos hkpos, ← abs_mul, abs_of_pos hkpos]
        congr 1; field_simp
      have e2 : (k : ℝ) * |α * dP - dN| = |(k : ℝ) * α * dP - k * dN| := by
        rw [← abs_of_pos hkpos, ← abs_mul, abs_of_pos hkpos]
        congr 1; ring
      rw [e1, e2]
      have e3 : (ℓ : ℝ) * dP - k * dN = ((k : ℝ) * α * dP - k * dN) + ((ℓ : ℝ) - α * k) * dP := by ring
      have h4 : |((ℓ : ℝ) - α * k) * dP| ≤ dd := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg dP : (0:ℝ) ≤ dP), abs_sub_comm]
        have : (dP : ℝ) ≤ dd := by rw [hdd]; push_cast; linarith [(Nat.cast_nonneg dN : (0:ℝ) ≤ dN)]
        calc |α * k - ℓ| * dP ≤ 1 * dP := mul_le_mul_of_nonneg_right hαk (Nat.cast_nonneg _)
          _ ≤ dd := by linarith
      have hdd0 : 0 ≤ dd := Nat.cast_nonneg _
      rw [e3]
      calc _ ≤ |(k : ℝ) * α * dP - k * dN| + |((ℓ : ℝ) - α * k) * dP| := abs_add_le _ _
        _ ≤ _ := by linarith
    have hk2 : ((2 : ℝ) ^ k) ^ (|(ℓ : ℝ) / k * dP - dN| / 2) =
        (2 : ℝ) ^ ((k : ℝ) * |(ℓ : ℝ) / k * dP - dN| / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have hk3 : ((2 : ℝ) ^ k) ^ (|α * dP - dN| / 2) =
        (2 : ℝ) ^ ((k : ℝ) * |α * dP - dN| / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have hk4 : ((2 : ℝ) ^ k) ^ (|α * dP - dN| / 2) ≤ (n : ℝ) ^ (|α * dP - dN| / 2) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hkn) (by positivity)
    rw [hk2]
    calc (2 : ℝ) ^ ((k : ℝ) * |(ℓ : ℝ) / k * dP - dN| / 2) * (2 : ℝ) ^ (dd / 2)
        = (2 : ℝ) ^ ((k : ℝ) * |(ℓ : ℝ) / k * dP - dN| / 2 + dd / 2) := by
          rw [Real.rpow_add (by norm_num)]
      _ ≤ (2 : ℝ) ^ (3 * dd / 2 + (k : ℝ) * |α * dP - dN| / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ (3 * dd / 2) * ((2 : ℝ) ^ ((k : ℝ) * |α * dP - dN| / 2)) := by
          rw [Real.rpow_add (by norm_num)]
      _ ≤ _ := by
          rw [← hk3]
          exact mul_le_mul_of_nonneg_left hk4 (by positivity)
  refine le_trans ?_ (step4.trans step3)
  rw [Real.rpow_neg (by norm_num), ← one_div, one_div_mul_one_div]
  exact one_div_le_one_div_of_le (by positivity) key


theorem facts (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (n : ℕ) (hn : 4 ≤ n) :
    ∃ k ℓ : ℕ, 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) ∧ 2 ^ ℓ ≤ ⌊(n : ℝ) ^ α⌋₊ ∧ ⌊(n : ℝ) ^ α⌋₊ < 2 ^ (ℓ + 1) ∧
      ℓ ≤ k ∧ 1 ≤ k ∧ |α * k - ℓ| ≤ 1 ∧ α * Real.logb 2 n < ℓ + 1 ∧
      (k : ℝ) ≤ Real.logb 2 n ∧ Real.logb 2 n < k + 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hnpos : (0 : ℝ) < n := by linarith
  set A : ℕ := ⌊(n : ℝ) ^ α⌋₊ with hA
  have hrp1 : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn1 hα.le
  have hrpn : (n : ℝ) ^ α ≤ n := by
    calc (n : ℝ) ^ α ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hα1
      _ = n := Real.rpow_one _
  have hA1 : 1 ≤ A := by rw [hA, Nat.one_le_floor_iff]; exact hrp1
  have hAle : (A : ℝ) ≤ (n : ℝ) ^ α := Nat.floor_le (by positivity)
  have hAlt : (n : ℝ) ^ α < A + 1 := Nat.lt_floor_add_one _
  have hAn : A ≤ n := by exact_mod_cast hAle.trans hrpn
  set k := Nat.log 2 n with hk
  set ℓ := Nat.log 2 A with hℓ
  have hk1 : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hk2 : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hl1 : 2 ^ ℓ ≤ A := Nat.pow_log_le_self 2 (by omega)
  have hl2 : A < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) A
  have hlk : ℓ ≤ k := by
    have : 2 ^ ℓ < 2 ^ (k + 1) := lt_of_le_of_lt (hl1.trans hAn) hk2
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 this
    omega
  have hk1' : 1 ≤ k := by
    by_contra h
    have : k = 0 := by omega
    rw [this] at hk2
    omega
  have hkR1 : (2 : ℝ) ^ k ≤ n := by exact_mod_cast hk1
  have hkR2 : (n : ℝ) < 2 ^ (k + 1) := by exact_mod_cast hk2
  have hlR1 : (2 : ℝ) ^ ℓ ≤ (n : ℝ) ^ α := le_trans (by exact_mod_cast hl1) hAle
  have hlR2 : (n : ℝ) ^ α < 2 ^ (ℓ + 1) := by
    have : A + 1 ≤ 2 ^ (ℓ + 1) := hl2
    have : (A : ℝ) + 1 ≤ 2 ^ (ℓ + 1) := by exact_mod_cast this
    linarith
  set L := Real.logb 2 n with hL
  have hLk1 : (k : ℝ) ≤ L := by
    rw [hL, Real.le_logb_iff_rpow_le (by norm_num) hnpos]
    simpa using hkR1
  have hLk2 : L < k + 1 := by
    rw [hL, Real.logb_lt_iff_lt_rpow (by norm_num) hnpos]
    have : ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ))) = 2 ^ (k + 1) := by rw [Real.rpow_natCast]
    push_cast at this
    rw [this]; exact hkR2
  have hαL1 : (ℓ : ℝ) ≤ α * L := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hlR1
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      Real.logb_rpow_eq_mul_logb_of_pos hnpos, mul_one] at this
  have hαL2 : α * L < ℓ + 1 := by
    have := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hlR2
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      Real.logb_rpow_eq_mul_logb_of_pos hnpos, mul_one] at this
    push_cast at this
    exact this
  refine ⟨k, ℓ, hk1, hk2, hl1, hl2, hlk, hk1', ?_, hαL2, hLk1, hLk2⟩
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg hα.le (sub_nonneg.2 hLk2.le)]
  · nlinarith [mul_nonneg hα.le (sub_nonneg.2 hLk1)]


theorem clause_arith (k ℓ dP dN : ℕ) (α : ℝ) (hk : 1 ≤ k) (hαk : |α * k - ℓ| ≤ 1)
    (hb : |(ℓ : ℝ) * dP - k * dN| ≤ k) (hd : 2 * (dP + dN) ≤ k) : |α * dP - dN| ≤ 2 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hd' : (2 : ℝ) * (dP + dN) ≤ k := by exact_mod_cast hd
  have hdP : (0 : ℝ) ≤ dP := Nat.cast_nonneg _
  have hdN : (0 : ℝ) ≤ dN := Nat.cast_nonneg _
  have e : (k : ℝ) * (α * dP - dN) = ((ℓ : ℝ) * dP - k * dN) + (α * k - ℓ) * dP := by ring
  have h1 : (k : ℝ) * |α * dP - dN| ≤ 2 * k := by
    rw [← abs_of_pos hkpos, ← abs_mul, abs_of_pos hkpos, e]
    calc _ ≤ |(ℓ : ℝ) * dP - k * dN| + |(α * k - ℓ) * dP| := abs_add_le _ _
      _ ≤ k + dP := by
          rw [abs_mul, abs_of_nonneg hdP]
          have := mul_le_mul_of_nonneg_right hαk hdP
          linarith
      _ ≤ 2 * k := by linarith
  by_contra h
  push_neg at h
  nlinarith


theorem relrkAB_univ {F : Type*} [Field F] {d : ℕ} (A B : ℕ) (P : Finset (Fin d))
    (Q : MvPolynomial (Var d (sizeFn P A B)) F) :
    relrkAB A B P Finset.univ Q =
      ((coeffMatrix P Finset.univ Q).rank : ℝ) / √((A : ℝ) ^ P.card * (B : ℝ) ^ Pᶜ.card) := by
  unfold relrkAB
  simp [Finset.compl_eq_univ_sdiff]

theorem core_pos (F : Type*) [Field F] (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (n d : ℕ) (hn : 4 ≤ n)
    (hd : 1 ≤ d) (k ℓ : ℕ) (hkn : 2 ^ k ≤ n) (hnk : n < 2 ^ (k + 1))
    (hA1 : 2 ^ ℓ ≤ ⌊(n : ℝ) ^ α⌋₊) (hA2 : ⌊(n : ℝ) ^ α⌋₊ < 2 ^ (ℓ + 1))
    (hlk : ℓ ≤ k) (hk1 : 1 ≤ k) (hαk : |α * k - ℓ| ≤ 1) (hℓ : 1 ≤ ℓ)
    (hLk2 : Real.logb 2 n < k + 1) :
    ∃ (P : Finset (Fin d)) (ρ : IMMVar n d → Option (Var d (sizeFn P ⌊(n : ℝ) ^ α⌋₊ n))),
      IsPartPreserving Prod.fst Sigma.fst ρ ∧
      (2 : ℝ) ^ (-(3 * (d : ℝ) / 2)) * (1 / (n : ℝ) ^ (|α * (P.card : ℝ) - (Pᶜ.card : ℝ)| / 2)) ≤
        relrk n α P Finset.univ (projection F ρ (imm F n d)) ∧
      (2 * (d : ℝ) ≤ Real.logb 2 n → |α * (P.card : ℝ) - (Pᶜ.card : ℝ)| ≤ 2) := by
  obtain ⟨P, hP⟩ := (SetMultCost.proposition_2_6 F k ℓ d hℓ hlk hd).1
  obtain ⟨ρ0, hpp0, hrel0⟩ := (SetMultCost.proposition_2_6 F k ℓ d hℓ hlk hd).2 P hP
  obtain ⟨ρ', hpp', hproj⟩ := embed_exists (F := F) (2 ^ k) n (2 ^ ℓ) ⌊(n : ℝ) ^ α⌋₊ d
    (by positivity) hkn hA1 hd P ρ0
  have hcard : P.card + Pᶜ.card = d := by
    rw [Finset.card_add_card_compl]; simp
  refine ⟨P, ρ', hpp' hpp0, ?_, ?_⟩
  · rw [relrk, hproj]
    set Q := projection F ρ0 (imm F (2 ^ k) d) with hQ
    have hle := sizeFn_le (P := P) hA1 hkn
    have hrank := rank_le_emb (F := F) hle P Finset.univ Q
    have hrel1 : 1 / ((2 : ℝ) ^ k) ^ (|((ℓ : ℝ) / k) * (P.card : ℝ) - (Pᶜ.card : ℝ)| / 2) ≤
        ((coeffMatrix P Finset.univ (rename (embV hle) Q)).rank : ℝ) /
          √(((2 : ℝ) ^ ℓ) ^ P.card * ((2 : ℝ) ^ k) ^ Pᶜ.card) := by
      rw [relrkAB_univ] at hrel0
      refine le_trans (by simpa using hrel0) ?_
      exact div_le_div_of_nonneg_right (by exact_mod_cast hrank) (Real.sqrt_nonneg _)
    have := arith k ℓ P.card Pᶜ.card _ n α _ hk1 hkn hnk hA1 hA2 hαk hrel1
    rw [hcard] at this
    rw [relrkAB_univ]
    exact this
  · intro h2d
    have hb := hP d le_rfl
    have hfP : P.filter (fun i : Fin d => i.1 < d) = P := Finset.filter_true_of_mem fun i _ => i.2
    have hfN : Pᶜ.filter (fun i : Fin d => i.1 < d) = Pᶜ := Finset.filter_true_of_mem fun i _ => i.2
    rw [hfP, hfN] at hb
    have hb' : |(ℓ : ℝ) * P.card - k * Pᶜ.card| ≤ k := by exact_mod_cast hb
    have h2 : 2 * (P.card + Pᶜ.card) ≤ k := by
      rw [hcard]
      have : (2 * d : ℝ) < k + 1 := lt_of_le_of_lt h2d hLk2
      have : 2 * d < k + 1 := by exact_mod_cast this
      omega
    exact clause_arith k ℓ P.card Pᶜ.card α hk1 hαk hb' h2

theorem rank_pos_of_ne_zero {F m n : Type*} [Field F] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n F) (i : m) (j : n) (h : A i j ≠ 0) : 1 ≤ A.rank := by
  by_contra hr
  have h0 : A.rank = 0 := by omega
  rw [Matrix.rank] at h0
  have h1 : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 h0
  have h2 : A.mulVecLin (Pi.single j 1) ∈ LinearMap.range A.mulVecLin := LinearMap.mem_range_self _ _
  rw [h1, Submodule.mem_bot] at h2
  apply h
  have := congrFun h2 i
  simpa [Matrix.mulVec_single_one] using this

theorem prod_fin1 {R : Type*} [CommRing R] :
    ∀ {d' : ℕ} (M : Fin d' → Matrix (Fin 1) (Fin 1) R) (a b : Fin 1),
      ((List.ofFn M).prod) a b = ∏ i, M i 0 0 := by
  intro d'
  induction d' with
  | zero => intro M a b; simp [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
  | succ d' ih =>
    intro M a b
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply, Fin.prod_univ_succ]
    simp [ih, Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]

theorem core_zero (F : Type*) [Field F] (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (n d : ℕ) (hn : 4 ≤ n)
    (hd : 1 ≤ d) (hA1 : 1 ≤ ⌊(n : ℝ) ^ α⌋₊) (hA2 : ⌊(n : ℝ) ^ α⌋₊ < 2)
    (hlt : (n : ℝ) ^ α < 2) (hαL : α * Real.logb 2 n < 1) :
    ∃ (P : Finset (Fin d)) (ρ : IMMVar n d → Option (Var d (sizeFn P ⌊(n : ℝ) ^ α⌋₊ n))),
      IsPartPreserving Prod.fst Sigma.fst ρ ∧
      (2 : ℝ) ^ (-(3 * (d : ℝ) / 2)) * (1 / (n : ℝ) ^ (|α * (P.card : ℝ) - (Pᶜ.card : ℝ)| / 2)) ≤
        relrk n α P Finset.univ (projection F ρ (imm F n d)) ∧
      (2 * (d : ℝ) ≤ Real.logb 2 n → |α * (P.card : ℝ) - (Pᶜ.card : ℝ)| ≤ 2) := by
  have hAeq : ⌊(n : ℝ) ^ α⌋₊ = 1 := by omega
  set P : Finset (Fin d) := Finset.univ.erase ⟨0, hd⟩ with hPdef
  have hPc : Pᶜ = {⟨0, hd⟩} := by
    ext i; simp [hPdef]
  have hPcard : P.card + 1 = d := by
    have := Finset.card_add_card_compl P
    rw [hPc] at this; simpa using this
  have hNcard : Pᶜ.card = 1 := by rw [hPc]; simp
  have hz : ∀ i : Fin d, 0 < sizeFn P 1 1 i := fun i => by unfold sizeFn; split_ifs <;> norm_num
  let ρ0 : IMMVar 1 d → Option (Var d (sizeFn P 1 1)) := fun x => some ⟨x.1, ⟨0, hz x.1⟩⟩
  have hpp0 : IsPartPreserving Prod.fst Sigma.fst ρ0 := by
    intro x y h
    simp only [ρ0, Option.some.injEq] at h
    subst h; rfl
  obtain ⟨ρ', hpp', hproj⟩ := embed_exists (F := F) 1 n 1 ⌊(n : ℝ) ^ α⌋₊ d
    (by norm_num) (by omega) hA1 hd P ρ0
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  -- the polynomial in the size-one world
  set s : Var d (sizeFn P 1 1) →₀ ℕ := ∑ i : Fin d, Finsupp.single ⟨i, ⟨0, hz i⟩⟩ 1 with hs
  have hQ0 : projection F ρ0 (imm F 1 d) = monomial s 1 := by
    unfold projection imm
    rw [dif_pos (by norm_num), aeval_matrix_prod, List.map_ofFn, prod_fin1, hs, monomial_sum_one]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Function.comp, Matrix.map_apply, Matrix.of_apply, ρ0, aeval_X]
    rfl
  have hrank1 : 1 ≤ (coeffMatrix P Finset.univ (projection F ρ0 (imm F 1 d))).rank := by
    refine rank_pos_of_ne_zero _ (fun i => ⟨0, hz i.1⟩) (fun i => ⟨0, hz i.1⟩) ?_
    simp only [coeffMatrix, Matrix.of_apply, hQ0]
    have : partialMonomial (Finset.univ ∩ P) (fun i : ↥(Finset.univ ∩ P) => (⟨0, hz i.1⟩ : Fin (sizeFn P 1 1 i.1))) +
        partialMonomial (Finset.univ \ P) (fun i : ↥(Finset.univ \ P) => (⟨0, hz i.1⟩ : Fin (sizeFn P 1 1 i.1))) = s := by
      simp only [partialMonomial, hs]
      rw [Finset.sum_coe_sort (Finset.univ ∩ P) (fun i => Finsupp.single (⟨i, ⟨0, hz i⟩⟩ : Var d (sizeFn P 1 1)) 1),
        Finset.sum_coe_sort (Finset.univ \ P) (fun i => Finsupp.single (⟨i, ⟨0, hz i⟩⟩ : Var d (sizeFn P 1 1)) 1),
        Finset.sum_inter_add_sum_sdiff]
    rw [this, coeff_monomial]; simp
  refine ⟨P, ρ', hpp' hpp0, ?_, ?_⟩
  · have hA' : ((⌊(n : ℝ) ^ α⌋₊ : ℕ) : ℝ) = 1 := by rw [hAeq]; simp
    rw [relrk, hproj, relrkAB_univ, hA', hNcard]
    have hle := sizeFn_le (P := P) hA1 (by omega : 1 ≤ n)
    have hrank := rank_le_emb (F := F) hle P Finset.univ (projection F ρ0 (imm F 1 d))
    have hr1 : (1 : ℝ) ≤ ((coeffMatrix P Finset.univ (rename (embV hle) (projection F ρ0 (imm F 1 d)))).rank : ℝ) := by
      exact_mod_cast hrank.trans' hrank1
    generalize ((coeffMatrix P Finset.univ (rename (embV hle) (projection F ρ0 (imm F 1 d)))).rank : ℝ) = r at hr1 ⊢
    have hPr : (P.card : ℝ) + 1 = d := by exact_mod_cast hPcard
    have hP0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    simp only [Nat.cast_one, one_pow, one_mul, pow_one]
    have h1 : 1 / √(n : ℝ) ≤ r / √(n : ℝ) :=
      div_le_div_of_nonneg_right hr1 (Real.sqrt_nonneg _)
    refine le_trans ?_ h1
    have hexp : (1 - α * P.card) / 2 ≤ |α * (P.card : ℝ) - 1| / 2 := by
      have := neg_abs_le (α * (P.card : ℝ) - 1)
      linarith
    have h3 : 1 / (n : ℝ) ^ (|α * (P.card : ℝ) - 1| / 2) ≤ 1 / (n : ℝ) ^ ((1 - α * P.card) / 2) :=
      one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_le hn1 hexp)
    have h4 : 1 / (n : ℝ) ^ ((1 - α * P.card) / 2) = (n : ℝ) ^ (α * P.card / 2) / √(n : ℝ) := by
      rw [show (1 - α * P.card) / 2 = 1 / 2 - α * P.card / 2 by ring, Real.rpow_sub hnpos,
        Real.sqrt_eq_rpow]
      rw [one_div_div]
    have h5 : (n : ℝ) ^ (α * P.card / 2) ≤ (2 : ℝ) ^ ((P.card : ℝ) / 2) := by
      rw [show α * P.card / 2 = α * ((P.card : ℝ) / 2) by ring, Real.rpow_mul hnpos.le]
      exact Real.rpow_le_rpow (by positivity) hlt.le (by positivity)
    have h6 : (2 : ℝ) ^ (-(3 * (d : ℝ) / 2)) * (2 : ℝ) ^ ((P.card : ℝ) / 2) ≤ 1 := by
      rw [← Real.rpow_add (by norm_num)]
      apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      linarith
    calc (2 : ℝ) ^ (-(3 * (d : ℝ) / 2)) * (1 / (n : ℝ) ^ (|α * (P.card : ℝ) - 1| / 2))
        ≤ (2 : ℝ) ^ (-(3 * (d : ℝ) / 2)) * ((n : ℝ) ^ (α * P.card / 2) / √(n : ℝ)) := by
          rw [← h4]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ (2 : ℝ) ^ (-(3 * (d : ℝ) / 2)) * ((2 : ℝ) ^ ((P.card : ℝ) / 2) / √(n : ℝ)) := by
          gcongr
      _ = ((2 : ℝ) ^ (-(3 * (d : ℝ) / 2)) * (2 : ℝ) ^ ((P.card : ℝ) / 2)) / √(n : ℝ) := by ring
      _ ≤ 1 / √(n : ℝ) := div_le_div_of_nonneg_right h6 (Real.sqrt_nonneg _)
  · intro h2d
    rw [hNcard]
    have hPr : (P.card : ℝ) + 1 = d := by exact_mod_cast hPcard
    have hP0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    have : α * (2 * d) ≤ α * Real.logb 2 n := mul_le_mul_of_nonneg_left h2d hα.le
    have h7 : α * P.card ≤ α * d := mul_le_mul_of_nonneg_left (by linarith) hα.le
    have h8 : 0 ≤ α * P.card := mul_nonneg hα.le hP0
    rw [abs_le]
    constructor <;> push_cast <;> linarith

end SetMultCost.Dev.C27

namespace SetMultCost
open SetMultCost.Dev.C27

theorem chk_corollary_2_7 (F : Type*) [Field F] (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (n d : ℕ)
    (hn : 4 ≤ n) (hd : 1 ≤ d) :
    ∃ (P : Finset (Fin d)) (ρ : IMMVar n d → Option (Var d (sizeFn P ⌊(n : ℝ) ^ α⌋₊ n))),
      IsPartPreserving Prod.fst Sigma.fst ρ ∧
      IsSetMultilinearOn Sigma.fst Finset.univ (projection F ρ (imm F n d)) ∧
      (2 : ℝ) ^ (-(3 * (d : ℝ) / 2)) * (1 / (n : ℝ) ^ (|α * (P.card : ℝ) - (Pᶜ.card : ℝ)| / 2)) ≤
        relrk n α P Finset.univ (projection F ρ (imm F n d)) ∧
      (2 * (d : ℝ) ≤ Real.logb 2 n → |α * (P.card : ℝ) - (Pᶜ.card : ℝ)| ≤ 2) ∧
      ∀ Φ : Circuit (IMMVar n d) F, Φ.value = imm F n d →
        ∃ Φ' : Circuit (Var d (sizeFn P ⌊(n : ℝ) ^ α⌋₊ n)) F,
          Φ'.value = projection F ρ (imm F n d) ∧ Φ'.size = Φ.size ∧
          (∀ Δ, Φ.HasProductDepthLE Δ → Φ'.HasProductDepthLE Δ) ∧
          (Φ.IsSetMultilinear Prod.fst → Φ'.IsSetMultilinear Sigma.fst) := by
  obtain ⟨k, ℓ, hkn, hnk, hA1, hA2, hlk, hk1, hαk, hαL, hLk1, hLk2⟩ := facts α hα hα1 n hn
  obtain ⟨P, ρ, hpp, hrel, hcl⟩ : ∃ (P : Finset (Fin d))
      (ρ : IMMVar n d → Option (Var d (sizeFn P ⌊(n : ℝ) ^ α⌋₊ n))),
      IsPartPreserving Prod.fst Sigma.fst ρ ∧
      (2 : ℝ) ^ (-(3 * (d : ℝ) / 2)) * (1 / (n : ℝ) ^ (|α * (P.card : ℝ) - (Pᶜ.card : ℝ)| / 2)) ≤
        relrk n α P Finset.univ (projection F ρ (imm F n d)) ∧
      (2 * (d : ℝ) ≤ Real.logb 2 n → |α * (P.card : ℝ) - (Pᶜ.card : ℝ)| ≤ 2) := by
    by_cases hℓ : 1 ≤ ℓ
    · exact core_pos F α hα hα1 n d hn hd k ℓ hkn hnk hA1 hA2 hlk hk1 hαk hℓ hLk2
    · have h0 : ℓ = 0 := by omega
      subst h0
      have hA1' : 1 ≤ ⌊(n : ℝ) ^ α⌋₊ := by simpa using hA1
      have hA2' : ⌊(n : ℝ) ^ α⌋₊ < 2 := by simpa using hA2
      have hlt : (n : ℝ) ^ α < 2 := by
        have h1 : (n : ℝ) ^ α < (⌊(n : ℝ) ^ α⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (⌊(n : ℝ) ^ α⌋₊ : ℝ) + 1 ≤ 2 := by exact_mod_cast hA2'
        linarith
      exact core_zero F α hα hα1 n d hn hd hA1' hA2' hlt (by simpa using hαL)
  refine ⟨P, ρ, hpp, ?_, hrel, hcl, ?_⟩
  · exact (smo_iff Sigma.fst Finset.univ _).2 (wh_projection hpp (imm_wh n d))
  · intro Φ hΦ
    refine ⟨mapC ρ Φ, ?_, mapC_size ρ Φ, fun Δ h => mapC_depth ρ Φ Δ h,
      fun h => mapC_sm Prod.fst Sigma.fst ρ hpp Φ h⟩
    show (mapC ρ Φ).nodeValue Φ.root = _
    rw [mapC_nodeValue ρ Φ Φ.root]
    exact congrArg _ hΦ

end SetMultCost
end

theorem solution : type_of% @SetMultCost.chk_corollary_2_7 := @SetMultCost.chk_corollary_2_7
