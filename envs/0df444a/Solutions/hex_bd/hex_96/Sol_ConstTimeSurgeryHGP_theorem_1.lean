-- Prove2me | solution 1 for ConstTimeSurgeryHGP.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:32:24.003085+00:00
-- url     : https://prove2.me/submissions/6b62c13d-85c5-475d-a342-9b4553406af6

import Mathlib
import Definitions.hex_b6.hex_85.Def_ConstTimeSurgeryHGP_Gadget
import Theorems.hex_15.hex_5a.Thm_ConstTimeSurgeryHGP_proposition_5
import Theorems.hex_56.hex_99.Thm_ConstTimeSurgeryHGP_proposition_6

open ConstTimeSurgeryHGP
open scoped Kronecker

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Thm1Aux

open BasedComplex

/-- Over a field, a vector orthogonal to `ker A` lies in the range of `Aᵀ`. -/
lemma mem_range_transpose {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n (ZMod 2)) (v : n → ZMod 2) (hv : ∀ w, A.mulVec w = 0 → v ⬝ᵥ w = 0) :
    ∃ u : m → ZMod 2, v = A.transpose.mulVec u := by
  have hmem : dotProductEquiv (ZMod 2) n v ∈
      (LinearMap.ker (Matrix.mulVecLin A)).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
    simp [hv w hw]
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hmem
  obtain ⟨ψ, hψ⟩ := hmem
  refine ⟨(dotProductEquiv (ZMod 2) m).symm ψ, ?_⟩
  set u := (dotProductEquiv (ZMod 2) m).symm ψ with hu
  have hψu : ψ = dotProductEquiv (ZMod 2) m u := by rw [hu, LinearEquiv.apply_symm_apply]
  have key : ∀ w, u ⬝ᵥ A.mulVec w = v ⬝ᵥ w := by
    intro w
    have := congrArg (fun φ : Module.Dual (ZMod 2) (n → ZMod 2) => φ w) hψ
    simp only [LinearMap.dualMap_apply, Matrix.mulVecLin_apply, hψu] at this
    simpa using this
  funext j
  have := key (Pi.single j 1)
  rw [Matrix.dotProduct_mulVec, dotProduct_single, dotProduct_single, mul_one, mul_one] at this
  rw [Matrix.mulVec_transpose]
  exact this.symm

lemma kron_bd_apply {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Matrix α α (ZMod 2)) (B : Matrix β β (ZMod 2)) (u u' : α) (v v' : β) :
    (A ⊗ₖ (1 : Matrix β β (ZMod 2)) + (1 : Matrix α α (ZMod 2)) ⊗ₖ B) (u, v) (u', v') =
      A u u' * (if v = v' then 1 else 0) + (if u = u' then 1 else 0) * B v v' := by
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply]

lemma kron_bdT_mulVec {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Matrix α α (ZMod 2)) (B : Matrix β β (ZMod 2)) (x : α × β → ZMod 2) (u : α) (v : β) :
    (A ⊗ₖ (1 : Matrix β β (ZMod 2)) + (1 : Matrix α α (ZMod 2)) ⊗ₖ B).transpose.mulVec x (u, v) =
      A.transpose.mulVec (fun u' => x (u', v)) u + B.transpose.mulVec (fun v' => x (u, v')) v := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Fintype.sum_prod_type]
  simp only [kron_bd_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun u' _ => ?_
    simp [ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']
  · rw [Finset.sum_eq_single u]
    · simp
    · intro u' _ hu'
      simp [hu']
    · simp

lemma kron_bd_mulVec {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Matrix α α (ZMod 2)) (B : Matrix β β (ZMod 2)) (x : α × β → ZMod 2) (u : α) (v : β) :
    (A ⊗ₖ (1 : Matrix β β (ZMod 2)) + (1 : Matrix α α (ZMod 2)) ⊗ₖ B).mulVec x (u, v) =
      A.mulVec (fun u' => x (u', v)) u + B.mulVec (fun v' => x (u, v')) v := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  simp only [kron_bd_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun u' _ => ?_
    simp [ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']
  · rw [Finset.sum_eq_single u]
    · simp
    · intro u' _ hu'
      simp [Ne.symm hu']
    · simp

/-- The coboundary of the tensor product acts factorwise. -/
lemma sum_tensor' {G D : BasedComplex} {M : Type} [AddCommMonoid M] (f : (tensor G D).Cell → M) :
    ∑ p, f p = ∑ u : G.Cell, ∑ v : D.Cell, f (u, v) :=
  Fintype.sum_prod_type f

lemma tensor_bdT_mulVec {G D : BasedComplex} (x : (tensor G D).Cell → ZMod 2) (u : G.Cell)
    (v : D.Cell) :
    (tensor G D).bd.transpose.mulVec x (u, v) =
      G.bd.transpose.mulVec (fun u' => x (u', v)) u +
        D.bd.transpose.mulVec (fun v' => x (u, v')) v :=
  kron_bdT_mulVec G.bd D.bd x u v

/-- The boundary of the tensor product acts factorwise. -/
lemma tensor_bd_mulVec {G D : BasedComplex} (x : (tensor G D).Cell → ZMod 2) (u : G.Cell)
    (v : D.Cell) :
    (tensor G D).bd.mulVec x (u, v) =
      G.bd.mulVec (fun u' => x (u', v)) u + D.bd.mulVec (fun v' => x (u, v')) v :=
  kron_bd_mulVec G.bd D.bd x u v

lemma wt_eq_sum {X : Type} [Fintype X] (x : X → ZMod 2) :
    wt x = ∑ a, if x a ≠ 0 then 1 else 0 := by
  unfold wt; rw [Finset.card_filter]

lemma zmod2_eq_one (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
  revert x hx; decide

lemma two_add_self {X : Type} (u : X → ZMod 2) : u + u = 0 := by
  funext p; exact CharTwo.add_self_eq_zero (u p)

/-- A chain orthogonal to all cycles of its degree is a coboundary of a chain one degree lower. -/
lemma exists_coboundary (G : BasedComplex) (k : ℤ) (z : G.Cell → ZMod 2) (hz : G.IsChain k z)
    (horth : ∀ w, G.IsChain k w → G.bd.mulVec w = 0 → z ⬝ᵥ w = 0) :
    ∃ α, G.IsChain (k - 1) α ∧ z = G.bd.transpose.mulVec α := by
  classical
  obtain ⟨u, hu⟩ := mem_range_transpose G.bd z (by
    intro w hw
    let wk : G.Cell → ZMod 2 := fun e => if G.deg e = k then w e else 0
    have hwk : G.IsChain k wk := by
      intro e he
      by_contra h
      exact he (if_neg h)
    have hbwk : G.bd.mulVec wk = 0 := by
      funext e'
      have h0 := congrFun hw e'
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0 ⊢
      by_cases he' : G.deg e' + 1 = k
      · rw [← h0]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hbe : G.bd e' e = 0
        · simp [hbe]
        · have := G.bd_deg e' e hbe
          simp only [wk, if_pos (by omega : G.deg e = k)]
      · refine Finset.sum_eq_zero fun e _ => ?_
        by_cases hbe : G.bd e' e = 0
        · simp [hbe]
        · have := G.bd_deg e' e hbe
          simp only [wk, if_neg (by omega : ¬ G.deg e = k), mul_zero]
    have hzw : z ⬝ᵥ w = z ⬝ᵥ wk := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : G.deg e = k
      · simp [wk, he]
      · have : z e = 0 := by by_contra h; exact he (hz e h)
        simp [this]
    rw [hzw]
    exact horth wk hwk hbwk)
  let α : G.Cell → ZMod 2 := fun e => if G.deg e = k - 1 then u e else 0
  refine ⟨α, ?_, ?_⟩
  · intro e he
    by_contra h
    exact he (if_neg h)
  · funext e
    rw [hu]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    by_cases he : G.deg e = k
    · refine Finset.sum_congr rfl fun e' _ => ?_
      by_cases hbe : G.bd e' e = 0
      · simp [hbe]
      · have := G.bd_deg e' e hbe
        simp only [α, if_pos (by omega : G.deg e' = k - 1)]
    · have h1 : (∑ e', G.bd e' e * α e') = 0 := by
        refine Finset.sum_eq_zero fun e' _ => ?_
        by_cases hbe : G.bd e' e = 0
        · simp [hbe]
        · have := G.bd_deg e' e hbe
          simp only [α, if_neg (by omega : ¬ G.deg e' = k - 1), mul_zero]
      rw [h1]
      have hze : z e = 0 := by by_contra h; exact he (hz e h)
      rw [← hze, hu]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]

lemma zmod2_add_eq_zero : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide

lemma chain_add {X : BasedComplex} {k : ℤ} {u v : X.Cell → ZMod 2} (hu : X.IsChain k u)
    (hv : X.IsChain k v) : X.IsChain k (u + v) := by
  intro p hp
  by_cases h : u p = 0
  · have : v p ≠ 0 := by simpa [h] using hp
    exact hv p this
  · exact hu p h

lemma coboundary_chain (X : BasedComplex) (k : ℤ) (y : X.Cell → ZMod 2) (hy : X.IsChain k y) :
    X.IsChain (k + 1) (X.bd.transpose.mulVec y) := by
  intro e he
  obtain ⟨e', _, he'⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have h1 : X.bd e' e ≠ 0 := left_ne_zero_of_mul he'
  have h2 : y e' ≠ 0 := right_ne_zero_of_mul he'
  have := X.bd_deg e' e h1
  rw [hy e' h2] at this
  omega

lemma bdT_bdT (X : BasedComplex) (y : X.Cell → ZMod 2) :
    X.bd.transpose.mulVec (X.bd.transpose.mulVec y) = 0 := by
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, X.bd_sq, Matrix.transpose_zero,
    Matrix.zero_mulVec]

lemma cone_bd_mulVec {A C : BasedComplex} (f : ChainMap A C) (b : A.Cell → ZMod 2)
    (y : C.Cell → ZMod 2) :
    (cone f).bd.mulVec (Sum.elim b y : (cone f).Cell → ZMod 2) =
      (Sum.elim (A.bd.mulVec b) (f.mat.mulVec b + C.bd.mulVec y) : (cone f).Cell → ZMod 2) := by
  show (Matrix.fromBlocks A.bd 0 f.mat C.bd).mulVec (Sum.elim b y) = _
  rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec,
    add_zero]

lemma elim_split {A C : BasedComplex} (f : ChainMap A C) (z : (cone f).Cell → ZMod 2) :
    z = (Sum.elim (fun a => z (Sum.inl a)) (fun q => z (Sum.inr q)) : (cone f).Cell → ZMod 2) := by
  funext p; cases p <;> rfl

lemma chain_map {A C : BasedComplex} (f : ChainMap A C) {k : ℤ} {b : A.Cell → ZMod 2}
    (hb : A.IsChain k b) : C.IsChain k (f.mat.mulVec b) := by
  intro q hq
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  have h1 : f.mat q a ≠ 0 := left_ne_zero_of_mul ha
  have h2 : b a ≠ 0 := right_ne_zero_of_mul ha
  rw [f.mat_deg q a h1]
  exact hb a h2

lemma comm_mulVec {A C : BasedComplex} (f : ChainMap A C) (b : A.Cell → ZMod 2) :
    C.bd.mulVec (f.mat.mulVec b) = f.mat.mulVec (A.bd.mulVec b) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, f.comm]

lemma boundary_chain (X : BasedComplex) (k : ℤ) (y : X.Cell → ZMod 2) (hy : X.IsChain (k + 1) y) :
    X.IsChain k (X.bd.mulVec y) := by
  intro e he
  obtain ⟨e', _, he'⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have h1 : X.bd e e' ≠ 0 := left_ne_zero_of_mul he'
  have h2 : y e' ≠ 0 := right_ne_zero_of_mul he'
  have := X.bd_deg e e' h1
  rw [hy e' h2] at this
  omega

lemma bd_bd (X : BasedComplex) (y : X.Cell → ZMod 2) : X.bd.mulVec (X.bd.mulVec y) = 0 := by
  rw [Matrix.mulVec_mulVec, X.bd_sq, Matrix.zero_mulVec]

lemma kron_one_mulVec {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Matrix γ α (ZMod 2)) (x : α × β → ZMod 2) (q : γ) (v : β) :
    (A ⊗ₖ (1 : Matrix β β (ZMod 2))).mulVec x (q, v) = A.mulVec (fun u => x (u, v)) q := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']

lemma tensorId_mulVec {A C D : BasedComplex} (f : ChainMap A C) (x : (tensor A D).Cell → ZMod 2)
    (q : C.Cell) (v : D.Cell) :
    (f.tensorId D).mat.mulVec x (q, v) = f.mat.mulVec (fun u => x (u, v)) q :=
  kron_one_mulVec f.mat x q v

/-- `H_0(G ⊗ D) = 0` when `H_0(G) = H_{-1}(G) = 0`, `G` three-term and `D` two-term. -/
lemma tensor_H0 {G D : BasedComplex} (hG3 : IsThreeTerm G) (hD : IsTwoTerm D)
    (hH0 : G.HomologyVanishes 0) (hHm1 : G.HomologyVanishes (-1)) :
    (tensor G D).HomologyVanishes 0 := by
  classical
  have hGdeg : ∀ u, G.deg u = 1 ∨ G.deg u = 0 ∨ G.deg u = -1 := by
    intro u; have := hG3 u
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have hDdeg : ∀ v, D.deg v = 1 ∨ D.deg v = 0 := by
    intro v; have := hD v
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have hDbd1 : ∀ v v', D.deg v = 1 → D.bd v v' = 0 := by
    intro v v' hv; by_contra h; have := D.bd_deg v v' h; rcases hDdeg v' with h' | h' <;> omega
  have hDbd0 : ∀ v v', D.deg v' = 0 → D.bd v v' = 0 := by
    intro v v' hv'; by_contra h; have := D.bd_deg v v' h; rcases hDdeg v with h' | h' <;> omega
  intro a ⟨hach, hacyc⟩
  have hadeg : ∀ u v, a (u, v) ≠ 0 → G.deg u + D.deg v = 0 := fun u v h => hach (u, v) h
  have hcyc : ∀ u v, G.bd.mulVec (fun u' => a (u', v)) u + D.bd.mulVec (fun v' => a (u, v')) v
      = 0 := by
    intro u v
    have h1 := tensor_bd_mulVec a u v
    have h2 : (tensor G D).bd.mulVec a (u, v) = 0 := congrFun hacyc (u, v)
    rw [h1] at h2
    exact h2
  -- columns over `D_1` are `(-1)`-cycles of `G`
  have hA : ∀ v, ∃ β, G.IsChain (-1 + 1) β ∧
      (fun u => if D.deg v = 1 then a (u, v) else 0) = G.bd.mulVec β := by
    intro v
    refine hHm1 _ ⟨?_, ?_⟩
    · intro u hu
      by_cases hv : D.deg v = 1
      · simp only [if_pos hv] at hu; have := hadeg u v hu; omega
      · simp only [if_neg hv] at hu; exact absurd rfl hu
    · funext e
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hbe : G.bd e u = 0
      · rw [hbe, zero_mul]
      · by_cases hv : D.deg v = 1
        · simp only [if_pos hv]
          by_cases hau : a (u, v) = 0
          · rw [hau, mul_zero]
          · have h1 := hadeg u v hau
            have h2 := G.bd_deg e u hbe
            rcases hGdeg e with h3 | h3 | h3 <;> omega
        · simp only [if_neg hv, mul_zero]
  choose β hβ hβa using hA
  let b1 : (tensor G D).Cell → ZMod 2 := fun p => if D.deg p.2 = 1 then β p.2 p.1 else 0
  have hb1ch : (tensor G D).IsChain 1 b1 := by
    rintro ⟨u, v⟩ hp
    by_cases hv : D.deg v = 1
    · have h1 : β v u ≠ 0 := by simpa [b1, hv] using hp
      have := hβ v u h1
      show G.deg u + D.deg v = 1
      omega
    · exact absurd (by simp [b1, hv]) hp
  set a' : (tensor G D).Cell → ZMod 2 := a + (tensor G D).bd.mulVec b1 with ha'
  have ha'ch : (tensor G D).IsChain 0 a' :=
    chain_add hach (boundary_chain _ 0 b1 (by simpa using hb1ch))
  have ha'cyc : (tensor G D).bd.mulVec a' = 0 := by
    rw [ha', Matrix.mulVec_add, hacyc, bd_bd, add_zero]
  have ha'1 : ∀ u v, D.deg v = 1 → a' (u, v) = 0 := by
    intro u v hv
    have h1 := tensor_bd_mulVec b1 u v
    have hG : G.bd.mulVec (fun u' => b1 (u', v)) u = a (u, v) := by
      have e1 : (fun u' => b1 (u', v)) = β v := by funext u'; simp [b1, hv]
      rw [e1, ← hβa v]
      simp [hv]
    have hDp : D.bd.mulVec (fun v' => b1 (u, v')) v = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun v' _ => by rw [hDbd1 v v' hv, zero_mul]
    show a (u, v) + (tensor G D).bd.mulVec b1 (u, v) = 0
    rw [h1, hG, hDp, add_zero]
    exact CharTwo.add_self_eq_zero _
  -- columns over `D_0` are `0`-cycles of `G`
  have hB : ∀ v, ∃ α, G.IsChain (0 + 1) α ∧
      (fun u => if D.deg v = 0 then a' (u, v) else 0) = G.bd.mulVec α := by
    intro v
    refine hH0 _ ⟨?_, ?_⟩
    · intro u hu
      by_cases hv : D.deg v = 0
      · simp only [if_pos hv] at hu; have := ha'ch (u, v) hu
        change G.deg u + D.deg v = 0 at this
        omega
      · simp only [if_neg hv] at hu; exact absurd rfl hu
    · by_cases hv : D.deg v = 0
      · funext u
        have h1 := tensor_bd_mulVec a' u v
        have h2 : (tensor G D).bd.mulVec a' (u, v) = 0 := congrFun ha'cyc (u, v)
        rw [h1] at h2
        have hDp : D.bd.mulVec (fun v' => a' (u, v')) v = 0 := by
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_eq_zero fun v' _ => ?_
          by_cases hbv : D.bd v v' = 0
          · rw [hbv, zero_mul]
          · have := D.bd_deg v v' hbv
            rw [ha'1 u v' (by omega), mul_zero]
        rw [hDp, add_zero] at h2
        simpa [hv] using h2
      · funext u; simp [Matrix.mulVec, dotProduct, if_neg hv]
  choose α hα hαa using hB
  let b2 : (tensor G D).Cell → ZMod 2 := fun p => if D.deg p.2 = 0 then α p.2 p.1 else 0
  have hb2ch : (tensor G D).IsChain 1 b2 := by
    rintro ⟨u, v⟩ hp
    by_cases hv : D.deg v = 0
    · have h1 : α v u ≠ 0 := by simpa [b2, hv] using hp
      have := hα v u h1
      show G.deg u + D.deg v = 1
      omega
    · exact absurd (by simp [b2, hv]) hp
  have hb2 : (tensor G D).bd.mulVec b2 = a' := by
    funext p
    obtain ⟨u, v⟩ := p
    have h1 := tensor_bd_mulVec b2 u v
    rw [h1]
    by_cases hv : D.deg v = 0
    · have e1 : (fun u' => b2 (u', v)) = α v := by funext u'; simp [b2, hv]
      have hDp : D.bd.mulVec (fun v' => b2 (u, v')) v = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun v' _ => ?_
        by_cases hbv : D.bd v v' = 0
        · rw [hbv, zero_mul]
        · have := D.bd_deg v v' hbv
          have hv' : ¬ D.deg v' = 0 := by omega
          simp [b2, hv']
      rw [e1, ← hαa v, hDp, add_zero]
      simp [hv]
    · have hv1 : D.deg v = 1 := by rcases hDdeg v with h | h; exact h; exact absurd h hv
      have e1 : (fun u' => b2 (u', v)) = 0 := by funext u'; simp [b2, hv]
      have hDp : D.bd.mulVec (fun v' => b2 (u, v')) v = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun v' _ => by rw [hDbd1 v v' hv1, zero_mul]
      rw [e1, Matrix.mulVec_zero, hDp, add_zero, ha'1 u v hv1]
      rfl
  refine ⟨b2 + b1, by simpa using chain_add hb2ch hb1ch, ?_⟩
  rw [Matrix.mulVec_add, hb2, ha', add_assoc, two_add_self, add_zero]

/-- `H_1(G ⊗ D)` is spanned by `1_G ⊗ H_0(D)` modulo boundaries. -/
lemma tensor_H1 {G D : BasedComplex} (hG3 : IsThreeTerm G) (hD : IsTwoTerm D)
    (hH0 : G.HomologyVanishes 0)
    (hker : ∀ v, G.IsChain 1 v → (G.bd.mulVec v = 0 ↔ v = 0 ∨ v = G.onesAt 1))
    (b : (tensor G D).Cell → ZMod 2) (hbch : (tensor G D).IsChain 1 b)
    (hbcyc : (tensor G D).bd.mulVec b = 0) :
    ∃ y : D.Cell → ZMod 2, D.IsChain 0 y ∧ ∃ b', (tensor G D).IsChain (1 + 1) b' ∧
      b = tensorVec (G.onesAt 1) y + (tensor G D).bd.mulVec b' := by
  classical
  have hDdeg : ∀ v, D.deg v = 1 ∨ D.deg v = 0 := by
    intro v; have := hD v
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have hDbd1 : ∀ v v', D.deg v = 1 → D.bd v v' = 0 := by
    intro v v' hv; by_contra h; have := D.bd_deg v v' h; rcases hDdeg v' with h' | h' <;> omega
  have hbdeg : ∀ u v, b (u, v) ≠ 0 → G.deg u + D.deg v = 1 := fun u v h => hbch (u, v) h
  -- columns over `D_1` are `0`-cycles of `G`
  have hA : ∀ v, ∃ σ, G.IsChain (0 + 1) σ ∧
      (fun u => if D.deg v = 1 then b (u, v) else 0) = G.bd.mulVec σ := by
    intro v
    refine hH0 _ ⟨?_, ?_⟩
    · intro u hu
      by_cases hv : D.deg v = 1
      · simp only [if_pos hv] at hu; have := hbdeg u v hu; omega
      · simp only [if_neg hv] at hu; exact absurd rfl hu
    · by_cases hv : D.deg v = 1
      · funext u
        have h1 := tensor_bd_mulVec b u v
        have h2 : (tensor G D).bd.mulVec b (u, v) = 0 := congrFun hbcyc (u, v)
        rw [h1] at h2
        have hDp : D.bd.mulVec (fun v' => b (u, v')) v = 0 := by
          simp only [Matrix.mulVec, dotProduct]
          exact Finset.sum_eq_zero fun v' _ => by rw [hDbd1 v v' hv, zero_mul]
        rw [hDp, add_zero] at h2
        simpa [hv] using h2
      · funext u; simp [Matrix.mulVec, dotProduct, if_neg hv]
  choose σ hσ hσb using hA
  let b' : (tensor G D).Cell → ZMod 2 := fun p => if D.deg p.2 = 1 then σ p.2 p.1 else 0
  have hb'ch : (tensor G D).IsChain (1 + 1) b' := by
    rintro ⟨u, v⟩ hp
    by_cases hv : D.deg v = 1
    · have h1 : σ v u ≠ 0 := by simpa [b', hv] using hp
      have := hσ v u h1
      show G.deg u + D.deg v = 1 + 1
      omega
    · exact absurd (by simp [b', hv]) hp
  set b'' : (tensor G D).Cell → ZMod 2 := b + (tensor G D).bd.mulVec b' with hb''
  have hb''ch : (tensor G D).IsChain 1 b'' :=
    chain_add hbch (boundary_chain _ 1 b' hb'ch)
  have hb''cyc : (tensor G D).bd.mulVec b'' = 0 := by
    rw [hb'', Matrix.mulVec_add, hbcyc, bd_bd, add_zero]
  have hb''1 : ∀ u v, D.deg v = 1 → b'' (u, v) = 0 := by
    intro u v hv
    have h1 := tensor_bd_mulVec b' u v
    have hG : G.bd.mulVec (fun u' => b' (u', v)) u = b (u, v) := by
      have e1 : (fun u' => b' (u', v)) = σ v := by funext u'; simp [b', hv]
      rw [e1, ← hσb v]
      simp [hv]
    have hDp : D.bd.mulVec (fun v' => b' (u, v')) v = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun v' _ => by rw [hDbd1 v v' hv, zero_mul]
    show b (u, v) + (tensor G D).bd.mulVec b' (u, v) = 0
    rw [h1, hG, hDp, add_zero]
    exact CharTwo.add_self_eq_zero _
  -- columns over `D_0` lie in `ker ∂_{G,1} = {0, 1}`
  have hcol : ∀ v, D.deg v = 0 →
      (fun u => b'' (u, v)) = 0 ∨ (fun u => b'' (u, v)) = G.onesAt 1 := by
    intro v hv
    refine (hker _ ?_).mp ?_
    · intro u hu
      have := hb''ch (u, v) hu
      change G.deg u + D.deg v = 1 at this
      omega
    · funext u
      have h1 := tensor_bd_mulVec b'' u v
      have h2 : (tensor G D).bd.mulVec b'' (u, v) = 0 := congrFun hb''cyc (u, v)
      rw [h1] at h2
      have hDp : D.bd.mulVec (fun v' => b'' (u, v')) v = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun v' _ => ?_
        by_cases hbv : D.bd v v' = 0
        · rw [hbv, zero_mul]
        · have := D.bd_deg v v' hbv
          rw [hb''1 u v' (by omega), mul_zero]
      rw [hDp, add_zero] at h2
      exact h2
  let y : D.Cell → ZMod 2 := fun v =>
    if D.deg v = 0 ∧ (fun u => b'' (u, v)) = G.onesAt 1 then 1 else 0
  refine ⟨y, ?_, b', hb'ch, ?_⟩
  · intro v hv
    by_contra h
    exact hv (by simp [y, h])
  · have hb''eq : b'' = tensorVec (G.onesAt 1) y := by
      funext p
      obtain ⟨u, v⟩ := p
      show b'' (u, v) = G.onesAt 1 u * y v
      by_cases hv : D.deg v = 0
      · by_cases hc : (fun u => b'' (u, v)) = G.onesAt 1
        · have : b'' (u, v) = G.onesAt 1 u := congrFun hc u
          rw [this]
          simp [y, hv, hc]
        · have h0 : (fun u => b'' (u, v)) = 0 := by
            rcases hcol v hv with h | h
            · exact h
            · exact absurd h hc
          have : b'' (u, v) = 0 := congrFun h0 u
          rw [this]
          simp [y, hv, hc]
      · have hv1 : D.deg v = 1 := by rcases hDdeg v with h | h; exact h; exact absurd h hv
        rw [hb''1 u v hv1]
        simp [y, hv]
    rw [← hb''eq, hb'', add_assoc, two_add_self, add_zero]

lemma mulVec_mul_const' {α β : Type} [Fintype β] (A : Matrix α β (ZMod 2)) (x : β → ZMod 2)
    (c : ZMod 2) (k : α) : A.mulVec (fun i => x i * c) k = A.mulVec x k * c := by
  simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

lemma mulVec_const_mul' {α β : Type} [Fintype β] (A : Matrix α β (ZMod 2)) (x : β → ZMod 2)
    (c : ZMod 2) (k : α) : A.mulVec (fun i => c * x i) k = c * A.mulVec x k := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma inclVec_eq {A C : BasedComplex} (f : ChainMap A C) (x : C.Cell → ZMod 2) :
    inclVec f x = (Sum.elim 0 x : (cone f).Cell → ZMod 2) := rfl

lemma add_cancel_char2 {X : Type} (p q r : X → ZMod 2) : (p + q) + r + p = q + r := by
  funext i
  simp only [Pi.add_apply]
  have := CharTwo.add_self_eq_zero (p i)
  linear_combination this

lemma add_cancel_char2' {X : Type} (p x : X → ZMod 2) : x = p + (x + p) := by
  funext i
  simp only [Pi.add_apply]
  have := CharTwo.add_self_eq_zero (p i)
  linear_combination -this

/-- The homology of each deformed code `cone(g ⊗ id_D)` in degree 1. -/
lemma homology_part {C D G : BasedComplex} (hC : IsTwoTerm C) (hD : IsTwoTerm D)
    (c : C.Cell → ZMod 2) (g : ChainMap G C) (w : ℕ) (hg : IsMeasurementGadget g c w) :
    InclHomologySurjective (g.tensorId D) 1 ∧
      InclHomologyKernel (g.tensorId D) 1 (fun x => ∃ y : D.Cell → ZMod 2,
        D.IsChain 0 y ∧ (tensor C D).IsBoundary 1 (x + tensorVec c y)) := by
  classical
  obtain ⟨hG3, _, ⟨hH0, hHm1⟩, h3, _⟩ := hg
  have hA0 := tensor_H0 (D := D) hG3 hD hH0 hHm1
  have hDdeg : ∀ v, D.deg v = 1 ∨ D.deg v = 0 := by
    intro v; have := hD v
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have hCdeg : ∀ q, C.deg q = 1 ∨ C.deg q = 0 := by
    intro q; have := hC q
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have hones_chain : G.IsChain 1 (G.onesAt 1) := by
    intro e he; unfold BasedComplex.onesAt at he; by_contra h; exact he (if_neg h)
  have hones_cyc : G.bd.mulVec (G.onesAt 1) = 0 := (h3.2.1 _ hones_chain).mpr (Or.inr rfl)
  have hgones : g.mat.mulVec (G.onesAt 1) = c := h3.2.2
  have hf1 : ∀ y : D.Cell → ZMod 2,
      (g.tensorId D).mat.mulVec (tensorVec (G.onesAt 1) y) = tensorVec c y := by
    intro y; funext p; obtain ⟨q, v⟩ := p
    have h1 := tensorId_mulVec (D := D) g (tensorVec (G.onesAt 1) y) q v
    show (g.tensorId D).mat.mulVec (tensorVec (G.onesAt 1) y) (q, v) = c q * y v
    rw [h1]
    show g.mat.mulVec (fun u => G.onesAt 1 u * y v) q = c q * y v
    rw [mulVec_mul_const', hgones]
  have hD0 : ∀ y : D.Cell → ZMod 2, D.IsChain 0 y → D.bd.mulVec y = 0 := by
    intro y hy
    funext v
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun v' _ => ?_
    by_cases hv' : y v' = 0
    · rw [hv', mul_zero]
    · by_cases hb : D.bd v v' = 0
      · rw [hb, zero_mul]
      · have h1 := D.bd_deg v v' hb
        rw [hy v' hv'] at h1
        rcases hDdeg v with h | h <;> omega
  have hd1 : ∀ y : D.Cell → ZMod 2, D.IsChain 0 y →
      (tensor G D).bd.mulVec (tensorVec (G.onesAt 1) y) = 0 := by
    intro y hy; funext p; obtain ⟨u, v⟩ := p
    have h1 := tensor_bd_mulVec (tensorVec (G.onesAt 1) y) u v
    show (tensor G D).bd.mulVec (tensorVec (G.onesAt 1) y) (u, v) = 0
    rw [h1]
    show G.bd.mulVec (fun u' => G.onesAt 1 u' * y v) u +
      D.bd.mulVec (fun v' => G.onesAt 1 u * y v') v = 0
    rw [mulVec_mul_const', mulVec_const_mul', hones_cyc, hD0 y hy]
    simp
  refine ⟨?_, ?_⟩
  · -- surjectivity in degree 1
    intro z hz
    set a : (tensor G D).Cell → ZMod 2 := fun p => z (Sum.inl p) with hadef
    set x' : (tensor C D).Cell → ZMod 2 := fun q => z (Sum.inr q) with hx'def
    have hzs := elim_split (g.tensorId D) z
    have hcyc := hz.2
    rw [hzs, cone_bd_mulVec] at hcyc
    have hA : (tensor G D).bd.mulVec a = 0 := by
      funext p; exact congrFun hcyc (Sum.inl p)
    have hB : (g.tensorId D).mat.mulVec a + (tensor C D).bd.mulVec x' = 0 := by
      funext q; exact congrFun hcyc (Sum.inr q)
    have ha_chain : (tensor G D).IsChain 0 a := by
      intro p hp
      have := hz.1 (Sum.inl p) hp
      change (tensor G D).deg p + 1 = 1 at this
      omega
    have hx'_chain : (tensor C D).IsChain 1 x' := fun q hq => hz.1 (Sum.inr q) hq
    obtain ⟨b, hb, hab⟩ := hA0 a ⟨ha_chain, hA⟩
    refine ⟨x' + (g.tensorId D).mat.mulVec b,
      ⟨chain_add hx'_chain (chain_map _ hb), ?_⟩, ?_⟩
    · rw [Matrix.mulVec_add, comm_mulVec, ← hab, add_comm]
      exact hB
    · refine ⟨Sum.elim b 0, ?_, ?_⟩
      · intro p hp
        cases p with
        | inl p => change (tensor G D).deg p + 1 = 1 + 1; have := hb p hp; omega
        | inr q => exact absurd rfl hp
      · rw [cone_bd_mulVec, Matrix.mulVec_zero, add_zero, inclVec_eq, hzs, ← hab]
        funext p
        cases p with
        | inl p =>
          show z (Sum.inl p) + 0 = a p
          rw [add_zero]
        | inr q =>
          show z (Sum.inr q) + (x' q + ((g.tensorId D).mat.mulVec b) q) =
            ((g.tensorId D).mat.mulVec b) q
          rw [← add_assoc]
          show x' q + x' q + ((g.tensorId D).mat.mulVec b) q = ((g.tensorId D).mat.mulVec b) q
          rw [CharTwo.add_self_eq_zero, zero_add]
  · -- kernel in degree 1
    intro x hx
    constructor
    · rintro ⟨w', hw', hwx⟩
      have hws := elim_split (g.tensorId D) w'
      set b : (tensor G D).Cell → ZMod 2 := fun p => w' (Sum.inl p) with hbdef
      set yC : (tensor C D).Cell → ZMod 2 := fun q => w' (Sum.inr q) with hydef
      have hb_chain : (tensor G D).IsChain 1 b := by
        intro p hp
        have := hw' (Sum.inl p) hp
        change (tensor G D).deg p + 1 = 1 + 1 at this
        omega
      have hy_chain : (tensor C D).IsChain (1 + 1) yC := fun q hq => hw' (Sum.inr q) hq
      rw [hws, cone_bd_mulVec] at hwx
      have hbcyc : (tensor G D).bd.mulVec b = 0 := by
        funext p; exact (congrFun hwx (Sum.inl p)).symm
      have hxb : x = (g.tensorId D).mat.mulVec b + (tensor C D).bd.mulVec yC := by
        funext q; exact congrFun hwx (Sum.inr q)
      obtain ⟨y, hy, b', hb', hbb'⟩ := tensor_H1 hG3 hD hH0 h3.2.1 b hb_chain hbcyc
      refine ⟨y, hy, (g.tensorId D).mat.mulVec b' + yC, chain_add (chain_map _ hb') hy_chain, ?_⟩
      rw [hxb, hbb', Matrix.mulVec_add, hf1, ← comm_mulVec, Matrix.mulVec_add]
      exact add_cancel_char2 _ _ _
    · rintro ⟨y, hy, w', hw', hxw⟩
      refine ⟨Sum.elim (tensorVec (G.onesAt 1) y) w', ?_, ?_⟩
      · intro p hp
        cases p with
        | inl p =>
          obtain ⟨u, v⟩ := p
          have h1 : G.onesAt 1 u ≠ 0 := left_ne_zero_of_mul hp
          have h2 : y v ≠ 0 := right_ne_zero_of_mul hp
          change G.deg u + D.deg v + 1 = 1 + 1
          rw [hones_chain u h1, hy v h2]; rfl
        | inr q => exact hw' q hp
      · rw [cone_bd_mulVec, hd1 y hy, hf1, ← hxw, inclVec_eq]
        congr 1
        exact add_cancel_char2' _ _

/-- The size of degree 0 of each ancilla complex `G ⊗ D`. -/
lemma dim_part {C D G : BasedComplex} (hD : IsTwoTerm D) (c : C.Cell → ZMod 2)
    (g : ChainMap G C) (w : ℕ) (hg : IsMeasurementGadget g c w) (s : ℕ → ℕ)
    (h5 : GadgetCond5 G c s) :
    (tensor G D).dimAt 0 = G.dimAt 0 * D.dimAt 0 + G.dimAt (-1) * D.dimAt 1 ∧
      (tensor G D).dimAt 0 ≤ s (wt c) * max (D.dimAt 0) (D.dimAt 1) := by
  classical
  obtain ⟨hG3, _, _, _, _⟩ := hg
  have hGdeg : ∀ u, G.deg u = 1 ∨ G.deg u = 0 ∨ G.deg u = -1 := by
    intro u; have := hG3 u
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have hDdeg : ∀ v, D.deg v = 1 ∨ D.deg v = 0 := by
    intro v; have := hD v
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have hdim : (tensor G D).dimAt 0 = G.dimAt 0 * D.dimAt 0 + G.dimAt (-1) * D.dimAt 1 := by
    show (Finset.univ.filter fun p : G.Cell × D.Cell => G.deg p.1 + D.deg p.2 = 0).card = _
    have hset : (Finset.univ.filter fun p : G.Cell × D.Cell => G.deg p.1 + D.deg p.2 = 0) =
        ((Finset.univ.filter fun u => G.deg u = 0) ×ˢ (Finset.univ.filter fun v => D.deg v = 0)) ∪
        ((Finset.univ.filter fun u => G.deg u = -1) ×ˢ
          (Finset.univ.filter fun v => D.deg v = 1)) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_product]
      constructor
      · intro h
        rcases hGdeg u with h1 | h1 | h1 <;> rcases hDdeg v with h2 | h2 <;> omega
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
    rw [hset, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product]
    · rfl
    · rw [Finset.disjoint_left]
      rintro ⟨u, v⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
  refine ⟨hdim, ?_⟩
  rw [hdim]
  have h5' : G.dimAt 1 + G.dimAt 0 + G.dimAt (-1) ≤ s (wt c) := h5
  calc G.dimAt 0 * D.dimAt 0 + G.dimAt (-1) * D.dimAt 1
      ≤ G.dimAt 0 * max (D.dimAt 0) (D.dimAt 1) + G.dimAt (-1) * max (D.dimAt 0) (D.dimAt 1) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_left _ _))
          (Nat.mul_le_mul_left _ (le_max_right _ _))
    _ = (G.dimAt 0 + G.dimAt (-1)) * max (D.dimAt 0) (D.dimAt 1) := (add_mul _ _ _).symm
    _ ≤ s (wt c) * max (D.dimAt 0) (D.dimAt 1) := Nat.mul_le_mul_right _ (by omega)

end Thm1Aux

open Thm1Aux in
/-- Theorem 1 (arXiv:2603.02157v1, p. 13; corrected): fast surgery conditions 1-3, the homology
of each deformed code, and the space bound for the lifted gadgets `g[i] ⊗ id_D`. -/
theorem solution {C D : BasedComplex} (hC : IsTwoTerm C) (hD : IsTwoTerm D) {t : ℕ}
    (c : Fin t → C.Cell → ZMod 2) (hc : ∀ i, C.IsCycle 1 (c i))
    (hli : LinearIndependent (ZMod 2) c) {G : Fin t → BasedComplex}
    (g : ∀ i, ChainMap (G i) C) (w : ℕ) (hg : ∀ i, IsMeasurementGadget (g i) (c i) w)
    (s : ℕ → ℕ) (h5 : ∀ i, GadgetCond5 (G i) (c i) s)
    (d : ℕ) (hd1 : (d : ℕ∞) ≤ (tensor C D).sysDist 1)
    (hd2 : (d : ℕ∞) ≤ (tensor C D).cosysDist 1) :
    FastSurgeryCond1 (fun i => (g i).tensorId D) d ∧
      (∀ i, FastSurgeryCond2 (tensor (G i) D) d) ∧
      (∀ i, (∀ q, C.deg q = 0 →
          (Finset.univ.filter fun e => (G i).deg e = 0 ∧ (g i).mat q e ≠ 0).card ≤ 1) ∨
          (∀ y : D.Cell, D.deg y ≠ 1) →
        FastSurgeryCond3 ((g i).tensorId D)) ∧
      (∀ i, InclHomologySurjective ((g i).tensorId D) 1 ∧
        InclHomologyKernel ((g i).tensorId D) 1
          (fun x => ∃ y : D.Cell → ZMod 2,
            D.IsChain 0 y ∧ (tensor C D).IsBoundary 1 (x + tensorVec (c i) y))) ∧
      (∀ i, (tensor (G i) D).dimAt 0 =
          (G i).dimAt 0 * D.dimAt 0 + (G i).dimAt (-1) * D.dimAt 1 ∧
        (tensor (G i) D).dimAt 0 ≤ s (wt (c i)) * max (D.dimAt 0) (D.dimAt 1)) :=
  ⟨proposition_5 hC hD c hc hli g w hg d hd1 hd2,
    (proposition_6 hC hD c hc hli g w hg d hd1 hd2).1,
    (proposition_6 hC hD c hc hli g w hg d hd1 hd2).2,
    fun i => homology_part hC hD (c i) (g i) w (hg i),
    fun i => dim_part hD (c i) (g i) w (hg i) s (h5 i)⟩
