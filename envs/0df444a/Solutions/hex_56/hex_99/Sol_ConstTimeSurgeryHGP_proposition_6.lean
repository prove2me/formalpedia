-- Prove2me | solution 1 for ConstTimeSurgeryHGP.proposition_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:14:16.784649+00:00
-- url     : https://prove2.me/submissions/6eb57726-7a95-4eb1-8025-cf3747ff9d00

import Mathlib
import Definitions.hex_b6.hex_85.Def_ConstTimeSurgeryHGP_Gadget

open ConstTimeSurgeryHGP
open scoped Kronecker

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Prop6Aux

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

/-- Fast surgery condition 2: the meta-check distance of `G ⊗ D` is at least `d`. -/
lemma cond2 {C D G : BasedComplex} (hC : IsTwoTerm C) (hD : IsTwoTerm D)
    (c : C.Cell → ZMod 2) (hc : C.IsCycle 1 c) (hc0 : c ≠ 0) (g : ChainMap G C) (w : ℕ)
    (hg : IsMeasurementGadget g c w) (d : ℕ) (hd2 : (d : ℕ∞) ≤ (tensor C D).cosysDist 1) :
    FastSurgeryCond2 (tensor G D) d := by
  classical
  obtain ⟨hG3, _, ⟨hH0, _⟩, h3, _⟩ := hg
  have hGdeg : ∀ u, G.deg u = 1 ∨ G.deg u = 0 ∨ G.deg u = -1 := by
    intro u; have := hG3 u
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have hDdeg : ∀ v, D.deg v = 1 ∨ D.deg v = 0 := by
    intro v; have := hD v
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have hCdeg : ∀ q, C.deg q = 1 ∨ C.deg q = 0 := by
    intro q; have := hC q
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have hones_chain : G.IsChain 1 (G.onesAt 1) := by
    intro e he; unfold BasedComplex.onesAt at he; by_contra h; exact he (if_neg h)
  have hones_cyc : G.bd.mulVec (G.onesAt 1) = 0 := (h3.2.1 _ hones_chain).mpr (Or.inr rfl)
  -- no boundary into degree `-1` of `D`, none out of degree `1`
  have hDbd0 : ∀ v' v, D.deg v = 0 → D.bd v' v = 0 := by
    intro v' v hv
    by_contra h
    have := D.bd_deg v' v h
    rcases hDdeg v' with h' | h' <;> omega
  have hDbd1 : ∀ v' v, D.deg v' = 1 → D.bd v' v = 0 := by
    intro v' v hv'
    by_contra h
    have := D.bd_deg v' v h
    rcases hDdeg v with h' | h' <;> omega
  refine le_iInf₂ fun x hx => ?_
  obtain ⟨⟨hxch, hxcyc⟩, hxnb⟩ := hx
  have hxdeg : ∀ u v, x (u, v) ≠ 0 → G.deg u + D.deg v = 1 := fun u v h => hxch (u, v) h
  have hcocyc : ∀ u v, G.bd.transpose.mulVec (fun u' => x (u', v)) u +
      D.bd.transpose.mulVec (fun v' => x (u, v')) v = 0 := by
    intro u v
    have h1 := tensor_bdT_mulVec x u v
    have h2 := congrFun hxcyc (u, v)
    rw [h1] at h2
    exact h2
  -- the pairing with `1_G ⊗ e_v`
  let yD : D.Cell → ZMod 2 := fun v => ∑ u, G.onesAt 1 u * x (u, v)
  have hyD_cocyc : D.bd.transpose.mulVec yD = 0 := by
    funext v'
    have hcol : ∀ u, ∑ v, D.bd v v' * (G.onesAt 1 u * x (u, v)) =
        G.onesAt 1 u * G.bd.transpose.mulVec (fun u' => x (u', v')) u := by
      intro u
      have h' := zmod2_add_eq_zero _ _ (hcocyc u v')
      rw [h']
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, yD,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [hcol]
    have := Matrix.dotProduct_mulVec (G.onesAt 1) G.bd.transpose (fun u' => x (u', v'))
    rw [Matrix.vecMul_transpose, hones_cyc, zero_dotProduct] at this
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using this
  -- if the pairing vanishes, `x` is a coboundary
  have hyD_ne : yD ≠ 0 := by
    intro hyD0
    apply hxnb
    have hA : ∀ v, ∃ α, G.IsChain (1 - 1) α ∧
        (fun u => if D.deg v = 0 then x (u, v) else 0) = G.bd.transpose.mulVec α := by
      intro v
      refine exists_coboundary G 1 _ ?_ ?_
      · intro u hu
        by_cases hv : D.deg v = 0
        · simp only [if_pos hv] at hu; have := hxdeg u v hu; omega
        · simp only [if_neg hv] at hu; exact absurd rfl hu
      · intro w' hw'ch hw'cyc
        rcases (h3.2.1 w' hw'ch).mp hw'cyc with h0 | h1
        · rw [h0, dotProduct_zero]
        · rw [h1]
          by_cases hv : D.deg v = 0
          · have := congrFun hyD0 v
            simp only [yD, Pi.zero_apply] at this
            simp only [dotProduct, if_pos hv]
            rw [← this]
            exact Finset.sum_congr rfl fun u _ => mul_comm _ _
          · simp [dotProduct, if_neg hv]
    choose α hα hzα using hA
    let y1 : (tensor G D).Cell → ZMod 2 := fun p => if D.deg p.2 = 0 then α p.2 p.1 else 0
    have hy1ch : (tensor G D).IsChain 0 y1 := by
      rintro ⟨u, v⟩ hp
      by_cases hv : D.deg v = 0
      · have h1 : α v u ≠ 0 := by simpa [y1, hv] using hp
        have := hα v u h1
        show G.deg u + D.deg v = 0
        omega
      · exact absurd (by simp [y1, hv]) hp
    set x' : (tensor G D).Cell → ZMod 2 := x + (tensor G D).bd.transpose.mulVec y1 with hx'
    have hx'ch : (tensor G D).IsChain 1 x' :=
      chain_add hxch (coboundary_chain _ 0 y1 hy1ch)
    have hx'cyc : (tensor G D).bd.transpose.mulVec x' = 0 := by
      rw [hx', Matrix.mulVec_add, hxcyc, bdT_bdT, add_zero]
    have hx'0 : ∀ u v, D.deg v = 0 → x' (u, v) = 0 := by
      intro u v hv
      have h1 := tensor_bdT_mulVec y1 u v
      have hG : G.bd.transpose.mulVec (fun u' => y1 (u', v)) u = x (u, v) := by
        have e1 : (fun u' => y1 (u', v)) = α v := by
          funext u'; simp [y1, hv]
        rw [e1, ← hzα v]
        simp [hv]
      have hDp : D.bd.transpose.mulVec (fun v' => y1 (u, v')) v = 0 := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        exact Finset.sum_eq_zero fun v' _ => by rw [hDbd0 v' v hv, zero_mul]
      show x (u, v) + (tensor G D).bd.transpose.mulVec y1 (u, v) = 0
      rw [h1, hG, hDp, add_zero]
      exact CharTwo.add_self_eq_zero _
    have hB : ∀ v, ∃ β, G.IsChain (0 - 1) β ∧
        (fun u => if D.deg v = 1 then x' (u, v) else 0) = G.bd.transpose.mulVec β := by
      intro v
      refine exists_coboundary G 0 _ ?_ ?_
      · intro u hu
        by_cases hv : D.deg v = 1
        · simp only [if_pos hv] at hu; have := hx'ch (u, v) hu
          change G.deg u + D.deg v = 1 at this
          omega
        · simp only [if_neg hv] at hu; exact absurd rfl hu
      · intro w' hw'ch hw'cyc
        by_cases hv : D.deg v = 1
        · obtain ⟨s, hs, hws⟩ := hH0 w' ⟨hw'ch, hw'cyc⟩
          have hz : G.bd.transpose.mulVec (fun u => if D.deg v = 1 then x' (u, v) else 0) = 0 := by
            funext u
            have h1 := tensor_bdT_mulVec x' u v
            have h2 : (tensor G D).bd.transpose.mulVec x' (u, v) = 0 := congrFun hx'cyc (u, v)
            rw [h1] at h2
            have hDp : D.bd.transpose.mulVec (fun v' => x' (u, v')) v = 0 := by
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
              refine Finset.sum_eq_zero fun v' _ => ?_
              by_cases hbv : D.bd v' v = 0
              · rw [hbv, zero_mul]
              · have := D.bd_deg v' v hbv
                rw [hx'0 u v' (by omega), mul_zero]
            rw [hDp, add_zero] at h2
            simpa [hv] using h2
          rw [hws, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hz, zero_dotProduct]
        · simp [dotProduct, if_neg hv]
    choose β hβ hzβ using hB
    let y2 : (tensor G D).Cell → ZMod 2 := fun p => if D.deg p.2 = 1 then β p.2 p.1 else 0
    have hy2ch : (tensor G D).IsChain 0 y2 := by
      rintro ⟨u, v⟩ hp
      by_cases hv : D.deg v = 1
      · have h1 : β v u ≠ 0 := by simpa [y2, hv] using hp
        have := hβ v u h1
        show G.deg u + D.deg v = 0
        omega
      · exact absurd (by simp [y2, hv]) hp
    have hy2 : (tensor G D).bd.transpose.mulVec y2 = x' := by
      funext p
      obtain ⟨u, v⟩ := p
      have h1 := tensor_bdT_mulVec y2 u v
      rw [h1]
      by_cases hv : D.deg v = 1
      · have e1 : (fun u' => y2 (u', v)) = β v := by
          funext u'; simp [y2, hv]
        have hDp : D.bd.transpose.mulVec (fun v' => y2 (u, v')) v = 0 := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          refine Finset.sum_eq_zero fun v' _ => ?_
          by_cases hbv : D.bd v' v = 0
          · rw [hbv, zero_mul]
          · have := D.bd_deg v' v hbv
            have hv' : ¬ D.deg v' = 1 := by omega
            simp [y2, hv']
        rw [e1, ← hzβ v, hDp, add_zero]
        simp [hv]
      · have hv0 : D.deg v = 0 := by rcases hDdeg v with h | h; exact absurd h hv; exact h
        have e1 : (fun u' => y2 (u', v)) = 0 := by
          funext u'; simp [y2, hv]
        have hDp : D.bd.transpose.mulVec (fun v' => y2 (u, v')) v = 0 := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          exact Finset.sum_eq_zero fun v' _ => by rw [hDbd0 v' v hv0, zero_mul]
        rw [e1, Matrix.mulVec_zero, hDp, add_zero, hx'0 u v hv0]
        rfl
    refine ⟨y2 + y1, chain_add hy2ch hy1ch, ?_⟩
    rw [Matrix.mulVec_add, hy2, hx', add_assoc, two_add_self, add_zero]
  -- the pairing has weight at least `d`
  obtain ⟨b, hb⟩ : ∃ b, c b ≠ 0 := by
    by_contra h; push Not at h; exact hc0 (funext h)
  have hbdeg : C.deg b = 1 := hc.1 b hb
  have hcb : c b = 1 := zmod2_eq_one _ hb
  obtain ⟨v0, hv0⟩ : ∃ v0, yD v0 ≠ 0 := by
    by_contra h; push Not at h; exact hyD_ne (funext h)
  have hyDdeg : ∀ v, yD v ≠ 0 → D.deg v = 0 := by
    intro v hv
    obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    have h1 : G.onesAt 1 u ≠ 0 := left_ne_zero_of_mul hu
    have h2 : x (u, v) ≠ 0 := right_ne_zero_of_mul hu
    have := hxdeg u v h2
    have := hones_chain u h1
    omega
  let X : (tensor C D).Cell → ZMod 2 := fun p => (Pi.single b 1 : C.Cell → ZMod 2) p.1 * yD p.2
  have hXch : (tensor C D).IsChain 1 X := by
    rintro ⟨q, v⟩ hp
    have h1 : (Pi.single b 1 : C.Cell → ZMod 2) q ≠ 0 := left_ne_zero_of_mul hp
    have h2 : yD v ≠ 0 := right_ne_zero_of_mul hp
    have hq : q = b := by by_contra h; exact h1 (by simp [h])
    subst hq
    show C.deg q + D.deg v = 1
    rw [hbdeg, hyDdeg v h2]; rfl
  have hXcyc : (tensor C D).bd.transpose.mulVec X = 0 := by
    funext p
    obtain ⟨q, v⟩ := p
    have h1 := tensor_bdT_mulVec X q v
    rw [h1]
    have hC0 : C.bd.transpose.mulVec (fun q' => X (q', v)) q = 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      refine Finset.sum_eq_zero fun q' _ => ?_
      by_cases hq' : q' = b
      · subst hq'
        have : C.bd q' q = 0 := by
          by_contra h
          have := C.bd_deg q' q h
          rcases hCdeg q with h' | h' <;> omega
        rw [this, zero_mul]
      · simp [X, hq']
    have hD0 : D.bd.transpose.mulVec (fun v' => X (q, v')) v = 0 := by
      have := congrFun hyD_cocyc v
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at this ⊢
      simp only [X]
      calc ∑ v', D.bd v' v * ((Pi.single b 1 : C.Cell → ZMod 2) q * yD v')
          = (Pi.single b 1 : C.Cell → ZMod 2) q * ∑ v', D.bd v' v * yD v' := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v' _ => by ring
        _ = 0 := by rw [this, mul_zero]
    rw [hC0, hD0, add_zero]
    rfl
  have hXnb : ¬ (tensor C D).IsCoboundary 1 X := by
    rintro ⟨Y, _, hXY⟩
    let Z : (tensor C D).Cell → ZMod 2 := fun p => c p.1 * (Pi.single v0 1 : D.Cell → ZMod 2) p.2
    have hZ : (tensor C D).bd.mulVec Z = 0 := by
      funext p
      obtain ⟨q, v⟩ := p
      have h1 := tensor_bd_mulVec Z q v
      rw [h1]
      have hC0 : C.bd.mulVec (fun q' => Z (q', v)) q = 0 := by
        have := congrFun hc.2 q
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this ⊢
        simp only [Z]
        calc ∑ q', C.bd q q' * (c q' * (Pi.single v0 1 : D.Cell → ZMod 2) v)
            = (∑ q', C.bd q q' * c q') * (Pi.single v0 1 : D.Cell → ZMod 2) v := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun q' _ => by ring
          _ = 0 := by rw [this, zero_mul]
      have hD0 : D.bd.mulVec (fun v' => Z (q, v')) v = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun v' _ => ?_
        by_cases hv' : v' = v0
        · subst hv'
          rw [hDbd0 v v' (hyDdeg v' hv0), zero_mul]
        · simp [Z, hv']
      rw [hC0, hD0, add_zero]
      rfl
    have hpair : X ⬝ᵥ Z = 1 := by
      simp only [dotProduct]
      rw [sum_tensor' (fun p => X p * Z p)]
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single v0]
        · simp [X, Z, hcb, zmod2_eq_one _ hv0]
        · intro v _ hv; simp [X, Z, hv]
        · simp
      · intro q _ hq
        exact Finset.sum_eq_zero fun v _ => by simp [X, hq]
      · simp
    have : X ⬝ᵥ Z = 0 := by
      rw [hXY, ← Matrix.vecMul_transpose, Matrix.transpose_transpose, ← Matrix.dotProduct_mulVec,
        hZ, dotProduct_zero]
    rw [hpair] at this
    exact one_ne_zero this
  have hdX : (d : ℕ∞) ≤ wt X := le_trans hd2 (iInf₂_le X ⟨⟨hXch, hXcyc⟩, hXnb⟩)
  have hwtX : wt X = wt yD := by
    rw [wt_eq_sum, wt_eq_sum, sum_tensor' (fun p => if X p ≠ 0 then 1 else 0)]
    rw [Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun v _ => ?_
      simp [X]
    · intro q _ hq
      exact Finset.sum_eq_zero fun v _ => by simp [X, hq]
    · simp
  have hwt : wt yD ≤ wt x := by
    unfold wt
    calc (Finset.univ.filter fun v => yD v ≠ 0).card
        ≤ ((Finset.univ.filter fun p => x p ≠ 0).image
            (fun p : (tensor G D).Cell => (show G.Cell × D.Cell from p).2)).card := by
          refine Finset.card_le_card fun v hv => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
          have h2 : x (u, v) ≠ 0 := right_ne_zero_of_mul hu
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(u, v), h2, rfl⟩
      _ ≤ _ := Finset.card_image_le
  rw [hwtX] at hdX
  exact le_trans hdX (by exact_mod_cast hwt)

/-- Fast surgery condition 3 for `g ⊗ id_D` under the row-weight premise. -/
lemma cond3 {C D G : BasedComplex} (hD : IsTwoTerm D) (c : C.Cell → ZMod 2) (g : ChainMap G C)
    (w : ℕ) (hg : IsMeasurementGadget g c w)
    (H : (∀ q, C.deg q = 0 →
        (Finset.univ.filter fun e => G.deg e = 0 ∧ g.mat q e ≠ 0).card ≤ 1) ∨
        (∀ y : D.Cell, D.deg y ≠ 1)) :
    FastSurgeryCond3 (g.tensorId D) := by
  obtain ⟨_, _, _, _, ⟨_, _, _, hsp⟩⟩ := hg
  have hDdeg : ∀ v, D.deg v = 1 ∨ D.deg v = 0 := by
    intro v; have := hD v
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have hmat : ∀ (a : C.Cell) (b : D.Cell) (a' : G.Cell) (b' : D.Cell),
      (g.tensorId D).mat (a, b) (a', b') = g.mat a a' * (if b = b' then 1 else 0) := by
    intro a b a' b'
    show (g.mat ⊗ₖ (1 : Matrix D.Cell D.Cell (ZMod 2))) (a, b) (a', b') = _
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
  rintro ⟨u1, u2⟩ ⟨v1, v2⟩ hu hv huv ⟨q1, q2⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  rw [hmat] at h1 h2
  have hq2u : q2 = u2 := by by_contra h; simp [h] at h1
  have hq2v : q2 = v2 := by by_contra h; simp [h] at h2
  subst hq2u
  subst hq2v
  have hg1 : g.mat q1 u1 ≠ 0 := by simpa using h1
  have hg2 : g.mat q1 v1 ≠ 0 := by simpa using h2
  have hu1v1 : u1 ≠ v1 := fun h => huv (by rw [h])
  have hdu := g.mat_deg q1 u1 hg1
  have hdv := g.mat_deg q1 v1 hg2
  change G.deg u1 + D.deg q2 = 1 at hu
  rcases hDdeg q2 with hq | hq
  · rcases H with H | H
    · have hcard := H q1 (by omega)
      have hmem1 : u1 ∈ Finset.univ.filter fun e => G.deg e = 0 ∧ g.mat q1 e ≠ 0 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨by omega, hg1⟩
      have hmem2 : v1 ∈ Finset.univ.filter fun e => G.deg e = 0 ∧ g.mat q1 e ≠ 0 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨by omega, hg2⟩
      exact hu1v1 (Finset.card_le_one.mp hcard u1 hmem1 v1 hmem2)
    · exact H q2 hq
  · have hcard := hsp.1 q1 (by omega)
    have hmem1 : u1 ∈ Finset.univ.filter fun e => G.deg e = 1 ∧ g.mat q1 e ≠ 0 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨by omega, hg1⟩
    have hmem2 : v1 ∈ Finset.univ.filter fun e => G.deg e = 1 ∧ g.mat q1 e ≠ 0 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨by omega, hg2⟩
    exact hu1v1 (Finset.card_le_one.mp hcard u1 hmem1 v1 hmem2)

end Prop6Aux

open Prop6Aux in
/-- Proposition 6 (arXiv:2603.02157v1, p. 15; corrected): fast surgery condition 2 (meta-check
distance) holds for every `G[i] ⊗ D`, and fast surgery condition 3 (disjointness) holds for
`g[i] ⊗ id_D` whenever every row of `g[i]_0` has weight at most one or `D_1 = 0`. -/
theorem solution {C D : BasedComplex} (hC : IsTwoTerm C) (hD : IsTwoTerm D) {t : ℕ}
    (c : Fin t → C.Cell → ZMod 2) (hc : ∀ i, C.IsCycle 1 (c i))
    (hli : LinearIndependent (ZMod 2) c) {G : Fin t → BasedComplex}
    (g : ∀ i, ChainMap (G i) C) (w : ℕ) (hg : ∀ i, IsMeasurementGadget (g i) (c i) w)
    (d : ℕ) (hd1 : (d : ℕ∞) ≤ (tensor C D).sysDist 1)
    (hd2 : (d : ℕ∞) ≤ (tensor C D).cosysDist 1) :
    (∀ i, FastSurgeryCond2 (tensor (G i) D) d) ∧
      (∀ i, (∀ q, C.deg q = 0 →
          (Finset.univ.filter fun e => (G i).deg e = 0 ∧ (g i).mat q e ≠ 0).card ≤ 1) ∨
          (∀ y : D.Cell, D.deg y ≠ 1) →
        FastSurgeryCond3 ((g i).tensorId D)) :=
  ⟨fun i => cond2 hC hD (c i) (hc i) (hli.ne_zero i) (g i) w (hg i) d hd2,
    fun i H => cond3 hD (c i) (g i) w (hg i) H⟩
