-- Prove2me | solution 1 for ChainMapHierarchy.lemma_III_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:10:46.210949+00:00
-- url     : https://prove2.me/submissions/0d869478-b280-4f5e-bd3e-d51d9e8ba89b

import Mathlib
import Definitions.hex_cf.hex_a7.Def_ChainMapHierarchy_Surgery

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

open ChainMapHierarchy
open BasedComplex

namespace CM9

variable {C : F2Complex}

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

lemma cfg_add_self {Q : Type} (a : Q → ZMod 2) : a + a = 0 := by
  funext q
  have : ∀ x : ZMod 2, x + x = 0 := by decide
  simp [this]

lemma sgn2_add (s t : ZMod 2) : sgn2 (s + t) = sgn2 s * sgn2 t := by
  rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases t with rfl | rfl <;>
    simp [sgn2] <;> decide

lemma mem_codeSpaceOf {Q : Type} [Fintype Q] (Zc Xc : Set (Q → ZMod 2)) (ψ : State Q) :
    ψ ∈ codeSpaceOf Zc Xc ↔ (∀ z ∈ Zc, zOp z *ᵥ ψ = ψ) ∧ (∀ x ∈ Xc, xOp x *ᵥ ψ = ψ) := by
  simp [codeSpaceOf, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

lemma sgn2_eq_one {t : ZMod 2} (h : sgn2 t = 1) : t = 0 := by
  by_contra ht
  simp only [sgn2, if_neg ht] at h
  norm_num at h

lemma xOp_mulVec' {Q : Type} [Fintype Q] (inst : Fintype (Cfg Q)) (a : Q → ZMod 2)
    (ψ : State Q) (y : Cfg Q) :
    @Matrix.mulVec (Cfg Q) (Cfg Q) ℂ _ inst (xOp a) ψ y = ψ (y + a) := by
  simp only [Matrix.mulVec, dotProduct, xOp, Matrix.of_apply]
  rw [Finset.sum_eq_single (y + a)]
  · have : y = y + a + a := by rw [add_assoc, cfg_add_self, add_zero]
    rw [if_pos this, one_mul]
  · intro t _ ht
    have : ¬ y = t + a := by
      intro h
      apply ht
      rw [h, add_assoc, cfg_add_self, add_zero]
    rw [if_neg this, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma zOp_mulVec' {Q : Type} [Fintype Q] (inst : Fintype (Cfg Q)) (b : Q → ZMod 2)
    (ψ : State Q) (y : Cfg Q) :
    @Matrix.mulVec (Cfg Q) (Cfg Q) ℂ _ inst (zOp b) ψ y = sgn2 (dot b y) * ψ y := by
  simp only [Matrix.mulVec, dotProduct, zOp, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single y]
  · rw [if_pos rfl]
  · intro t _ ht
    rw [if_neg (Ne.symm ht), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma cobd_basisVec (x p : C.ι) : C.cobdMap (C.basisVec x) p = C.bd x p := by
  simp [cobdMap, basisVec, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply]

lemma sum_degj (j : ℤ) (f : C.ι → ZMod 2) (hf : ∀ x, C.deg x ≠ j → f x = 0) :
    ∑ x, f x = ∑ q : {x : C.ι // C.deg x = j}, f q.1 := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x => C.deg x = j))
    (fun x _ hx => hf x (by simpa using hx))]
  rw [Finset.sum_subtype (p := fun x => C.deg x = j) (Finset.univ.filter fun x => C.deg x = j)
    (by simp) f]

def ext0 (C : F2Complex) (j : ℤ) : ({x : C.ι // C.deg x = j} → ZMod 2) →ₗ[ZMod 2] (C.ι → ZMod 2) where
  toFun u x := if h : C.deg x = j then u ⟨x, h⟩ else 0
  map_add' u v := by
    funext x
    by_cases h : C.deg x = j <;> simp [h]
  map_smul' c u := by
    funext x
    by_cases h : C.deg x = j <;> simp [h]

lemma ext0_apply_q (j : ℤ) (u : {x : C.ι // C.deg x = j} → ZMod 2) (q : {x : C.ι // C.deg x = j}) :
    ext0 C j u q.1 = u q := by
  simp [ext0, q.2]

lemma ext0_ne (j : ℤ) (u : {x : C.ι // C.deg x = j} → ZMod 2) (x : C.ι) (hx : C.deg x ≠ j) :
    ext0 C j u x = 0 := by
  simp [ext0, hx]

lemma cobd_ext0 (hC : C.IsChainComplex) (j : ℤ) (u : {x : C.ι // C.deg x = j} → ZMod 2) (z : C.ι) :
    C.cobdMap (ext0 C j u) z = if h : j + 1 = C.deg z then
      ∑ q : {x : C.ι // C.deg x = j}, C.bd q.1 z * u q else 0 := by
  have h1 : C.cobdMap (ext0 C j u) z = ∑ x, ext0 C j u x * C.bd x z := by
    simp [cobdMap, Matrix.vecMul, dotProduct]
  rw [h1, sum_degj j _ (fun x hx => by rw [ext0_ne j u x hx, zero_mul])]
  simp only [ext0_apply_q]
  split_ifs with h
  · refine Finset.sum_congr rfl (fun q _ => ?_)
    ring
  · refine Finset.sum_eq_zero (fun q _ => ?_)
    have : C.bd q.1 z = 0 := by
      by_contra hne
      have := hC.1 q.1 z hne
      rw [q.2] at this
      exact h this
    rw [this, mul_zero]

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_cases x with rfl | rfl <;> decide

lemma ofQ_ne (u : C.Qubit → ZMod 2) (x : C.ι) (hx : C.deg x ≠ 0) : C.ofQ u x = 0 := by
  simp [ofQ, hx]

lemma ofQ_apply_q (u : C.Qubit → ZMod 2) (q : C.Qubit) : C.ofQ u q.1 = u q := by
  simp [ofQ, q.2]

lemma sum_deg0 (f : C.ι → ZMod 2) (hf : ∀ x, C.deg x ≠ 0 → f x = 0) :
    ∑ x, f x = ∑ q : C.Qubit, f q.1 := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x => C.deg x = 0))
    (fun x _ hx => hf x (by simpa using hx))]
  rw [Finset.sum_subtype (p := fun x => C.deg x = 0) (Finset.univ.filter fun x => C.deg x = 0)
    (by simp) f]

lemma ofQ_add (u v : C.Qubit → ZMod 2) : C.ofQ (u + v) = C.ofQ u + C.ofQ v := by
  funext x
  by_cases hx : C.deg x = 0 <;> simp [ofQ, hx]

lemma ofQ_toQ (a : C.ι → ZMod 2) (ha : a ∈ C.degSubmodule 0) : C.ofQ (C.toQ a) = a := by
  funext x
  by_cases hx : C.deg x = 0
  · simp [ofQ, toQ, hx]
  · simp only [ofQ, dif_neg hx]
    exact (ha x hx).symm

lemma ofQ_mem_deg (u : C.Qubit → ZMod 2) : C.ofQ u ∈ C.degSubmodule 0 := by
  intro x hx
  exact ofQ_ne u x hx


/-! ### The hypergraph cluster state -/

/-- `d_0 x` restricted to the qubits. -/
def dQ (C : F2Complex) (x : Cfg (C.BasisAt (-1))) : Cfg C.Qubit :=
  fun e => ∑ v : C.BasisAt (-1), C.bd v.1 e.1 * x v

lemma dQ_add (x y : Cfg (C.BasisAt (-1))) : dQ C (x + y) = dQ C x + dQ C y := by
  funext e
  simp only [dQ, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dQ_zero : dQ C 0 = 0 := by
  funext e
  simp [dQ]

lemma dQ_single (v : C.BasisAt (-1)) : dQ C (Pi.single v 1) = C.toQ (C.cobdMap (C.basisVec v.1)) := by
  funext e
  simp only [dQ, toQ, cobd_basisVec]
  rw [Finset.sum_eq_single v]
  · simp
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, mul_zero]
  · simp

lemma sum_elim_add {A B : Type} (p q : A → ZMod 2) (r t : B → ZMod 2) :
    Sum.elim (p + q) (r + t) = Sum.elim p r + Sum.elim q t := by
  funext z
  rcases z with a | b <;> rfl

lemma cluster_support (ψa : State (ClusterQ C)) (hψ : ψa ∈ clusterSpace C)
    (x : Cfg (C.BasisAt (-1))) (zE : Cfg C.Qubit) (h : ψa (Sum.elim x zE) ≠ 0) : zE = dQ C x := by
  rw [clusterSpace, mem_codeSpaceOf] at hψ
  obtain ⟨hZ, _⟩ := hψ
  funext e
  have hu : Sum.elim (fun v : C.BasisAt (-1) => C.bdMap (C.basisVec e.1) v.1) (Pi.single e 1) ∈
      clusterZChecks C := ⟨e, rfl⟩
  have h1 := congrFun (hZ _ hu) (Sum.elim x zE)
  rw [zOp_mulVec'] at h1
  have h2 := sgn2_eq_one (mul_right_cancel₀ h (h1.trans (one_mul _).symm))
  simp only [dot, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at h2
  rw [Finset.sum_eq_single e (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul])
    (by simp), Pi.single_eq_same, one_mul] at h2
  have h3 : ∑ v : C.BasisAt (-1), C.bdMap (C.basisVec e.1) v.1 * x v = dQ C x e := by
    simp only [dQ, bdMap, basisVec, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
      Matrix.col_apply]
  rw [h3] at h2
  have h4 : zE e = -dQ C x e := eq_neg_of_add_eq_zero_right h2
  rw [h4]
  rcases zmod2_cases (dQ C x e) with h5 | h5 <;> rw [h5] <;> decide

lemma cluster_shift (ψa : State (ClusterQ C)) (hψ : ψa ∈ clusterSpace C) (v : C.BasisAt (-1))
    (z : Cfg (ClusterQ C)) :
    ψa (z + Sum.elim (Pi.single v 1) (dQ C (Pi.single v 1))) = ψa z := by
  rw [clusterSpace, mem_codeSpaceOf] at hψ
  obtain ⟨_, hX⟩ := hψ
  have hu : Sum.elim (Pi.single v 1) (C.toQ (C.cobdMap (C.basisVec v.1))) ∈ clusterXChecks C :=
    ⟨v, rfl⟩
  have h1 := congrFun (hX _ hu) z
  rw [xOp_mulVec'] at h1
  rw [dQ_single]
  exact h1

lemma cluster_const (ψa : State (ClusterQ C)) (hψ : ψa ∈ clusterSpace C)
    (x : Cfg (C.BasisAt (-1))) : ψa (Sum.elim x (dQ C x)) = ψa (Sum.elim 0 0) := by
  have key : ∀ S : Finset (C.BasisAt (-1)),
      ψa (Sum.elim (fun v => if v ∈ S then x v else 0) (dQ C fun v => if v ∈ S then x v else 0)) =
        ψa (Sum.elim 0 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have : (fun v : C.BasisAt (-1) => if v ∈ (∅ : Finset (C.BasisAt (-1))) then x v else 0) = 0 := by
        funext v
        simp
      rw [this, dQ_zero]
    | insert a S ha ih =>
      rcases zmod2_cases (x a) with hxa | hxa
      · have : (fun v => if v ∈ insert a S then x v else 0) = fun v => if v ∈ S then x v else 0 := by
          funext v
          by_cases hv : v = a
          · subst hv
            simp [ha, hxa]
          · simp [hv]
        rw [this, ih]
      · have : (fun v => if v ∈ insert a S then x v else 0) =
            (fun v => if v ∈ S then x v else 0) + Pi.single a 1 := by
          funext v
          by_cases hv : v = a
          · subst hv
            simp [ha, hxa]
          · simp [hv, Pi.single_eq_of_ne hv]
        rw [this, dQ_add, sum_elim_add, cluster_shift ψa hψ a, ih]
  have h := key Finset.univ
  simp only [Finset.mem_univ, if_true] at h
  exact h

lemma cluster_char (ψa : State (ClusterQ C)) (hψ : ψa ∈ clusterSpace C)
    (x : Cfg (C.BasisAt (-1))) (zE : Cfg C.Qubit) :
    ψa (Sum.elim x zE) = if zE = dQ C x then ψa (Sum.elim 0 0) else 0 := by
  by_cases h : zE = dQ C x
  · rw [if_pos h, h, cluster_const ψa hψ x]
  · rw [if_neg h]
    by_contra h'
    exact h (cluster_support ψa hψ x zE h')


/-! ### Measurement amplitudes -/

lemma sgn2_zero : sgn2 0 = 1 := by simp [sgn2]

lemma prod_sgn2 {α : Type} [Fintype α] (f : α → ZMod 2) : ∏ a, sgn2 (f a) = sgn2 (∑ a, f a) := by
  have key : ∀ s : Finset α, ∏ a ∈ s, sgn2 (f a) = sgn2 (∑ a ∈ s, f a) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [sgn2_zero]
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, sgn2_add]
  exact key Finset.univ

lemma measX_eq {A : Type} [Fintype A] (m x : Cfg A) :
    measState true m x = ((Real.sqrt 2 : ℂ)⁻¹) ^ Fintype.card A * sgn2 (∑ a, m a * x a) := by
  simp only [measState, basisAmp, if_true]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, prod_sgn2]

lemma measZ_eq {A : Type} [Fintype A] (m x : Cfg A) :
    measState false m x = if x = m then 1 else 0 := by
  simp only [measState, basisAmp]
  by_cases h : x = m
  · subst h
    simp
  · rw [if_neg h]
    have : ∃ a, x a ≠ m a := by
      by_contra hc
      push_neg at hc
      exact h (funext hc)
    obtain ⟨a, ha⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])

lemma sgn2_mul_self (t : ZMod 2) : sgn2 t * sgn2 t = 1 := by
  rcases zmod2_cases t with h | h <;> rw [h] <;> simp [sgn2]

lemma sgn2_add_one (t : ZMod 2) : sgn2 (t + 1) = -sgn2 t := by
  rcases zmod2_cases t with h | h <;> rw [h] <;> simp [sgn2] <;> decide

/-- Character sums over a subgroup given as a `Finset`. -/
lemma char_sum {α : Type} [AddCommGroup α] [Fintype α] [DecidableEq α] (Z : Finset α)
    (hZ : ∀ a ∈ Z, ∀ b ∈ Z, a + b ∈ Z) (hneg : ∀ a : α, a + a = 0) (ℓ : α → ZMod 2)
    (hℓ : ∀ a b, ℓ (a + b) = ℓ a + ℓ b) :
    ∑ c ∈ Z, sgn2 (ℓ c) = if ∀ c ∈ Z, ℓ c = 0 then (Z.card : ℂ) else 0 := by
  by_cases h : ∀ c ∈ Z, ℓ c = 0
  · rw [if_pos h]
    rw [Finset.sum_congr rfl (fun c hc => by rw [h c hc, sgn2_zero])]
    simp
  · rw [if_neg h]
    push_neg at h
    obtain ⟨c0, hc0, hl⟩ := h
    have hl1 : ℓ c0 = 1 := by
      rcases zmod2_cases (ℓ c0) with h1 | h1
      · exact absurd h1 hl
      · exact h1
    have hS : ∑ c ∈ Z, sgn2 (ℓ c) = ∑ c ∈ Z, sgn2 (ℓ (c + c0)) := by
      refine Finset.sum_nbij' (fun c => c + c0) (fun c => c + c0) (fun c hc => hZ c hc c0 hc0)
        (fun c hc => hZ c hc c0 hc0) (fun c _ => ?_) (fun c _ => ?_) (fun c _ => ?_)
      · show c + c0 + c0 = c
        rw [add_assoc, hneg, add_zero]
      · show c + c0 + c0 = c
        rw [add_assoc, hneg, add_zero]
      · show sgn2 (ℓ c) = sgn2 (ℓ (c + c0 + c0))
        rw [add_assoc, hneg, add_zero]
    have hS2 : ∑ c ∈ Z, sgn2 (ℓ (c + c0)) = -∑ c ∈ Z, sgn2 (ℓ c) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [hℓ, hl1, sgn2_add_one]
    rw [hS2] at hS
    have : (2 : ℂ) * ∑ c ∈ Z, sgn2 (ℓ c) = 0 := by
      rw [two_mul]
      nth_rewrite 1 [hS]
      ring
    simpa using this


/-! ### Chain maps -/

lemma ihom_bd_apply' (X Y : F2Complex) (x : X.ι) (y : Y.ι) (p : X.ι × Y.ι) :
    (ihom X Y).bd ((x, y) : X.ι × Y.ι) p =
      (if x = p.1 then Y.bd y p.2 else 0) + (if y = p.2 then X.bd p.1 x else 0) := by
  obtain ⟨p1, p2⟩ := p
  simp only [ihom, homBd, elemMap, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  · by_cases hx : x = p1
    · rw [if_pos hx, Finset.sum_eq_single p2]
      · simp [hx]
      · intro m _ hm
        simp [hm]
      · simp
    · rw [if_neg hx]
      exact Finset.sum_eq_zero (fun m _ => by simp [hx])
  · by_cases hy : y = p2
    · rw [if_pos hy, Finset.sum_eq_single p1]
      · simp [hy]
      · intro m _ hm
        simp [hm]
      · simp
    · rw [if_neg hy]
      exact Finset.sum_eq_zero (fun m _ => by simp [hy])

lemma ihom_cycle (X Y : F2Complex) (f : (ihom X Y).ι → ZMod 2)
    (hf : (ihom X Y).bdMap f = 0) : Y.bd * toMap f = toMap f * X.bd := by
  ext y x
  have h := congrFun hf (x, y)
  simp only [bdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at h
  change ∑ p : X.ι × Y.ι, (ihom X Y).bd ((x, y) : X.ι × Y.ι) p * f p = 0 at h
  simp only [ihom_bd_apply', add_mul, Finset.sum_add_distrib, Fintype.sum_prod_type] at h
  have e1 : ∑ p1 : X.ι, ∑ p2 : Y.ι, (if x = p1 then Y.bd y p2 else 0) * f (p1, p2) =
      ∑ m, Y.bd y m * f (x, m) := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb
      exact Finset.sum_eq_zero (fun m _ => by simp [Ne.symm hb])
    · simp
  have e2 : ∑ p1 : X.ι, ∑ p2 : Y.ι, (if y = p2 then X.bd p1 x else 0) * f (p1, p2) =
      ∑ m, X.bd m x * f (m, y) := by
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.sum_eq_single y]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  rw [e1, e2] at h
  simp only [Matrix.mul_apply, toMap]
  have h2 : ∑ m, Y.bd y m * f (x, m) = ∑ m, X.bd m x * f (m, y) := by
    have h3 := congrArg (· + ∑ m, X.bd m x * f (m, y)) h
    simp only [zero_add] at h3
    rw [add_assoc, zmod2_add_self, add_zero] at h3
    exact h3
  rw [h2]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  ring


lemma pair_bd (b u : C.ι → ZMod 2) : C.pair b (C.bd *ᵥ u) = C.pair (C.cobdMap b) u := by
  simp only [pair, cobdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun z _ => ?_))
  ring


section Main

variable {D : F2Complex}

/-- The pairing of the surgery phase. -/
def phiPair (φ : (chainMapComplex C D).ι → ZMod 2) (x : Cfg (C.BasisAt (-1))) (z' : Cfg D.Qubit) :
    ZMod 2 :=
  ∑ v : C.BasisAt (-1), ∑ e' : D.Qubit, φ (v.1, e'.1) * x v * z' e'

lemma phiPair_add (φ : (chainMapComplex C D).ι → ZMod 2) (x y : Cfg (C.BasisAt (-1)))
    (z' : Cfg D.Qubit) : phiPair φ (x + y) z' = phiPair φ x z' + phiPair φ y z' := by
  simp only [phiPair, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- `mX · a` for a cochain `a`. -/
def mdot (mX : Cfg (C.BasisAt (-1))) (a : C.ι → ZMod 2) : ZMod 2 :=
  ∑ v : C.BasisAt (-1), mX v * a v.1

lemma final_eq (φ : (chainMapComplex C D).ι → ZMod 2) (ψa : State (ClusterQ C))
    (hψ : ψa ∈ clusterSpace C) (L : State D.Qubit) (mX : Cfg (C.BasisAt (-1)))
    (mZ : Cfg C.Qubit) (z' : Cfg D.Qubit) :
    measureAncZ mZ (measureAncX mX (surgeryCZ C D φ *ᵥ surgInit ψa L)) z' =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ Fintype.card (C.BasisAt (-1)) * ψa (Sum.elim 0 0) * L z' *
        ∑ x ∈ Finset.univ.filter (fun x => dQ C x = mZ),
          sgn2 (∑ v, mX v * x v + phiPair φ x z') := by
  simp only [measureAncZ, measureAncX, kraus, measZ_eq]
  rw [Finset.sum_eq_single mZ]
  · rw [if_pos rfl, one_mul, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr (by congr; exact Subsingleton.elim _ _) (fun x _ => ?_)
    simp only [surgeryCZ, phaseOp, Matrix.mulVec_diagonal, surgInit, Sum.elim_inl, Sum.elim_inr,
      measX_eq]
    have hψx : ψa (Sum.elim (fun v => x v) fun e => mZ e) = ψa (Sum.elim x mZ) := rfl
    rw [hψx, cluster_char ψa hψ x mZ]
    by_cases h : dQ C x = mZ
    · rw [if_pos h.symm, if_pos h, sgn2_add]
      simp only [phiPair]
      ring
    · rw [if_neg (Ne.symm h), if_neg h]
      ring
  · intro x' _ hx'
    rw [if_neg hx', zero_mul]
  · simp


lemma reindex (x0 : Cfg (C.BasisAt (-1))) (mZ : Cfg C.Qubit) (hx0 : dQ C x0 = mZ)
    (g : Cfg (C.BasisAt (-1)) → ℂ) :
    ∑ x ∈ Finset.univ.filter (fun x => dQ C x = mZ), g x =
      ∑ c ∈ Finset.univ.filter (fun c => dQ C c = 0), g (x0 + c) := by
  refine Finset.sum_nbij' (fun x => x + x0) (fun c => x0 + c) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hx' : dQ C x = mZ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [dQ_add, hx', hx0, cfg_add_self]
  · intro c hc
    have hc' : dQ C c = 0 := (Finset.mem_filter.mp hc).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [dQ_add, hx0, hc', add_zero]
  · intro x _
    show x0 + (x + x0) = x
    rw [add_comm x x0, ← add_assoc, cfg_add_self, zero_add]
  · intro c _
    show x0 + c + x0 = c
    rw [add_comm x0 c, add_assoc, cfg_add_self, add_zero]
  · intro x _
    show g x = g (x0 + (x + x0))
    rw [add_comm x x0, ← add_assoc, cfg_add_self, zero_add]

/-- The restriction of a cochain to `B(C_{-1})`. -/
def toV (a : C.ι → ZMod 2) : Cfg (C.BasisAt (-1)) := fun v => a v.1

lemma ext0_toV (a : C.ι → ZMod 2) (ha : a ∈ C.degSubmodule (-1)) : ext0 C (-1) (toV a) = a := by
  funext x
  by_cases hx : C.deg x = -1
  · exact ext0_apply_q (-1) (toV a) ⟨x, hx⟩
  · rw [ext0_ne (-1) _ x hx, ha x hx]

lemma ext0_cocycle (hC : C.IsChainComplex) (c : Cfg (C.BasisAt (-1))) (hc : dQ C c = 0) :
    ext0 C (-1) c ∈ C.cocycles (-1) := by
  refine Submodule.mem_inf.mpr ⟨fun x hx => ext0_ne (-1) c x hx, LinearMap.mem_ker.mpr ?_⟩
  funext z
  rw [cobd_ext0 hC]
  split_ifs with h
  · have h0 : C.deg z = 0 := by omega
    have := congrFun hc ⟨z, h0⟩
    simp only [dQ, Pi.zero_apply] at this
    exact this
  · rfl

lemma dQ_toV (a : C.ι → ZMod 2) (ha : a ∈ C.cocycles (-1)) : dQ C (toV a) = 0 := by
  funext e
  have h1 : C.cobdMap a e.1 = 0 := by
    rw [LinearMap.mem_ker.mp (Submodule.mem_inf.mp ha).2]
    rfl
  have h2 : C.cobdMap a e.1 = ∑ x, a x * C.bd x e.1 := by
    simp [cobdMap, Matrix.vecMul, dotProduct]
  rw [h2, sum_degj (-1) _ (fun x hx => by rw [(Submodule.mem_inf.mp ha).1 x hx, zero_mul])] at h1
  simp only [dQ, toV, Pi.zero_apply]
  rw [← h1]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  ring

lemma mdot_ext0 (mX c : Cfg (C.BasisAt (-1))) : mdot mX (ext0 C (-1) c) = ∑ v, mX v * c v := by
  simp only [mdot, ext0_apply_q]

lemma phiPair_eq_pair (φ : (chainMapComplex C D).ι → ZMod 2) (c : Cfg (C.BasisAt (-1)))
    (z' : Cfg D.Qubit) : phiPair φ c z' = D.pair (D.ofQ z') (applyMap φ (ext0 C (-1) c)) := by
  simp only [pair, applyMap, toMap, Matrix.mulVec, dotProduct]
  rw [sum_deg0 _ (fun y hy => by rw [ofQ_ne z' y hy, zero_mul])]
  simp only [ofQ_apply_q]
  have : ∀ q : D.Qubit, ∑ x : C.dual.ι, φ (x, q.1) * ext0 C (-1) c x =
      ∑ v : C.BasisAt (-1), φ (v.1, q.1) * c v := by
    intro q
    have := sum_degj (C := C) (-1) (fun x => φ (x, q.1) * ext0 C (-1) c x)
      (fun x hx => by rw [ext0_ne (-1) c x hx, mul_zero])
    simp only [ext0_apply_q] at this
    exact this
  simp only [this, phiPair, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun e _ => ?_))
  ring

lemma applyMap_cobd (φ : (chainMapComplex C D).ι → ZMod 2)
    (hφ : (chainMapComplex C D).bdMap φ = 0) (a : C.ι → ZMod 2) :
    D.bd *ᵥ applyMap φ a = applyMap φ (C.cobdMap a) := by
  have h := ihom_cycle C.dual D φ hφ
  show D.bd *ᵥ (toMap φ *ᵥ a) = toMap φ *ᵥ (C.dual.bd *ᵥ a)
  calc D.bd *ᵥ (toMap φ *ᵥ a) = (D.bd * toMap φ) *ᵥ a := Matrix.mulVec_mulVec _ _ _
    _ = (toMap φ * C.dual.bd) *ᵥ a := congrArg (· *ᵥ a) h
    _ = toMap φ *ᵥ (C.dual.bd *ᵥ a) := (Matrix.mulVec_mulVec _ _ _).symm

lemma pair_xrep_cob (φ : (chainMapComplex C D).ι → ZMod 2)
    (hφ : (chainMapComplex C D).bdMap φ = 0) (LD : LogicalBasis D) (β : Fin LD.k)
    (u : C.ι → ZMod 2) : D.pair (LD.xrep β) (applyMap φ (C.cobdMap u)) = 0 := by
  rw [← applyMap_cobd φ hφ, pair_bd]
  have : D.cobdMap (LD.xrep β) = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp (LD.xrep_mem β)).2
  rw [this]
  simp [pair]

lemma pair_add_left (a b z : D.ι → ZMod 2) : D.pair (a + b) z = D.pair a z + D.pair b z := by
  simp [pair, add_mul, Finset.sum_add_distrib]

lemma phiPair_logical (φ : (chainMapComplex C D).ι → ZMod 2)
    (hφ : (chainMapComplex C D).bdMap φ = 0) (LD : LogicalBasis D) (sD : Fin LD.k → ZMod 2)
    (z' : Cfg D.Qubit) (hz : logState LD sD z' ≠ 0) (a : C.ι → ZMod 2) (ha : C.cobdMap a = 0) :
    D.pair (D.ofQ z') (applyMap φ a) = ∑ β, sD β * D.pair (LD.xrep β) (applyMap φ a) := by
  have hmem : D.ofQ z' - ∑ β, sD β • LD.xrep β ∈ D.coboundaries 0 := by
    by_contra h
    exact hz (by simp only [logState, if_neg h])
  obtain ⟨w, hw⟩ := LinearMap.mem_range.mp (Submodule.mem_inf.mp hmem).2
  have e : D.ofQ z' = ∑ β, sD β • LD.xrep β + D.cobdMap w := by
    rw [hw]
    abel
  rw [e, pair_add_left]
  have h0 : D.pair (D.cobdMap w) (applyMap φ a) = 0 := by
    rw [← pair_bd, applyMap_cobd φ hφ, ha]
    simp only [pair, applyMap]
    refine Finset.sum_eq_zero (fun x _ => ?_)
    refine mul_eq_zero_of_right _ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero (fun y _ => mul_eq_zero_of_right _ rfl)
  rw [h0, add_zero]
  simp only [pair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun β _ => Finset.sum_congr rfl (fun x _ => ?_))
  ring


lemma applyMap_add' (φ : (chainMapComplex C D).ι → ZMod 2) (a b : C.ι → ZMod 2) :
    applyMap φ (a + b) = applyMap φ a + applyMap φ b := Matrix.mulVec_add _ _ _

lemma applyMap_smul' (φ : (chainMapComplex C D).ι → ZMod 2) (t : ZMod 2) (a : C.ι → ZMod 2) :
    applyMap φ (t • a) = t • applyMap φ a := Matrix.mulVec_smul _ _ _

lemma xOp_zero {Q : Type} [Fintype Q] : xOp (0 : Q → ZMod 2) = 1 := by
  ext s t
  simp [xOp, Matrix.one_apply]

/-- The linear functional controlling the character. -/
def Lam (φ : (chainMapComplex C D).ι → ZMod 2) (LD : LogicalBasis D) (sD : Fin LD.k → ZMod 2)
    (mX : Cfg (C.BasisAt (-1))) : (C.ι → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun a := mdot mX a + ∑ β, sD β * D.pair (LD.xrep β) (applyMap φ a)
  map_add' a b := by
    simp only [applyMap_add']
    simp only [mdot, pair, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' t a := by
    simp only [applyMap_smul']
    simp only [mdot, pair, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_add]
    congr 1
    · refine Finset.sum_congr rfl (fun _ _ => ?_)
      ring
    · refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))
      ring

lemma zmod2_eq_of_add (a b : ZMod 2) (h : a + b = 0) : b = a := by
  rcases zmod2_cases a with ha | ha <;> rcases zmod2_cases b with hb | hb <;> rw [ha, hb] at h ⊢ <;>
    first | rfl | exact absurd h (by decide)

lemma char_cond (hC : C.IsChainComplex) (φ : (chainMapComplex C D).ι → ZMod 2)
    (hφ : (chainMapComplex C D).bdMap φ = 0) (cb : CohomBasis C (-1)) (LD : LogicalBasis D)
    (sD : Fin LD.k → ZMod 2) (z' : Cfg D.Qubit) (hz : logState LD sD z' ≠ 0)
    (mX : Cfg (C.BasisAt (-1))) (hmX : ∀ b ∈ C.coboundaries (-1), mdot mX b = 0) :
    (∀ c ∈ Finset.univ.filter (fun c => dQ C c = 0), ∑ v, mX v * c v + phiPair φ c z' = 0) ↔
      (∀ i, ∑ β, sD β * D.pair (LD.xrep β) (applyMap φ (cb.xrep i)) = mdot mX (cb.xrep i)) := by
  have hℓ : ∀ c, dQ C c = 0 →
      ∑ v, mX v * c v + phiPair φ c z' = Lam φ LD sD mX (ext0 C (-1) c) := by
    intro c hc
    have hcoc := ext0_cocycle hC c hc
    have hcob : C.cobdMap (ext0 C (-1) c) = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hcoc).2
    show _ = mdot mX (ext0 C (-1) c) + _
    rw [mdot_ext0, phiPair_eq_pair, phiPair_logical φ hφ LD sD z' hz _ hcob]
  constructor
  · intro h i
    have hci := cb.rep_mem i
    have hc : dQ C (toV (cb.xrep i)) = 0 := dQ_toV _ hci
    have h1 := h (toV (cb.xrep i)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    rw [hℓ _ hc, ext0_toV _ (Submodule.mem_inf.mp hci).1] at h1
    exact zmod2_eq_of_add _ _ h1
  · intro h c hc
    have hc' : dQ C c = 0 := (Finset.mem_filter.mp hc).2
    rw [hℓ c hc']
    have hle : C.cocycles (-1) ≤ LinearMap.ker (Lam φ LD sD mX) := by
      rw [← cb.span_eq]
      refine sup_le ?_ ?_
      · intro b hb
        rw [LinearMap.mem_ker]
        obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp (Submodule.mem_inf.mp hb).2
        show mdot mX (C.cobdMap u) + _ = 0
        rw [hmX _ hb, zero_add]
        exact Finset.sum_eq_zero (fun β _ => by rw [pair_xrep_cob φ hφ LD β u, mul_zero])
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        show mdot mX (cb.xrep i) + _ = 0
        rw [h i]
        rcases zmod2_cases (mdot mX (cb.xrep i)) with h1 | h1 <;> rw [h1] <;> decide
    exact LinearMap.mem_ker.mp (hle (ext0_cocycle hC c hc'))

lemma mulVec_mul' {Q : Type} [Fintype Q] (i1 i2 : Fintype (Cfg Q)) (M N : Op Q) (v : State Q) :
    @Matrix.mulVec _ _ ℂ _ i1 (@HMul.hMul (Op Q) (Op Q) (Matrix (Cfg Q) (Cfg Q) ℂ)
      (@instHMulOfFintypeOfMulOfAddCommMonoid (Cfg Q) (Cfg Q) (Cfg Q) ℂ i2 Complex.instMul
        Complex.instAddCommMonoid) M N) v =
      @Matrix.mulVec _ _ ℂ _ i1 M (@Matrix.mulVec _ _ ℂ _ i1 N v) := by
  have : i2 = i1 := Subsingleton.elim _ _
  subst this
  exact (Matrix.mulVec_mulVec v M N).symm

lemma pauli_apply (b : D.Qubit → ZMod 2) (Φ : State D.Qubit) (z' : Cfg D.Qubit) :
    (pauliOp 0 b *ᵥ Φ) z' = sgn2 (dot b z') * Φ z' := by
  unfold pauliOp
  rw [mulVec_mul', xOp_mulVec', add_zero, zOp_mulVec']





lemma pauli_apply' {Q : Type} [Fintype Q] (inst : Fintype (Cfg Q)) (a b : Q → ZMod 2)
    (Φ : State Q) (y : Cfg Q) :
    @Matrix.mulVec _ _ ℂ _ inst (pauliOp a b) Φ y = sgn2 (dot b (y + a)) * Φ (y + a) := by
  unfold pauliOp
  rw [mulVec_mul', xOp_mulVec', zOp_mulVec']

/-- The character sum over the fibre of `d_0`. -/
def Ssum (φ : (chainMapComplex C D).ι → ZMod 2) (mX : Cfg (C.BasisAt (-1))) (zE : Cfg C.Qubit)
    (z' : Cfg D.Qubit) : ℂ :=
  ∑ x ∈ Finset.univ.filter (fun x => dQ C x = zE), sgn2 (∑ v, mX v * x v + phiPair φ x z')

lemma meas_eq (φ : (chainMapComplex C D).ι → ZMod 2) (ψa : State (ClusterQ C))
    (hψ : ψa ∈ clusterSpace C) (L : State D.Qubit) (mX : Cfg (C.BasisAt (-1)))
    (zE : Cfg C.Qubit) (z' : Cfg D.Qubit) :
    measureAncX mX (surgeryCZ C D φ *ᵥ surgInit ψa L) (Sum.elim zE z') =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ Fintype.card (C.BasisAt (-1)) * ψa (Sum.elim 0 0) * L z' *
        Ssum φ mX zE z' := by
  simp only [measureAncX, kraus, Ssum]
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr (by congr; exact Subsingleton.elim _ _) (fun x _ => ?_)
  simp only [surgeryCZ, phaseOp, Matrix.mulVec_diagonal, surgInit, Sum.elim_inl, Sum.elim_inr,
    measX_eq]
  have hψx : ψa (Sum.elim (fun v => x v) fun e => zE e) = ψa (Sum.elim x zE) := rfl
  rw [hψx, cluster_char ψa hψ x zE]
  by_cases h : dQ C x = zE
  · rw [if_pos h.symm, if_pos h, sgn2_add]
    simp only [phiPair]
    ring
  · rw [if_neg (Ne.symm h), if_neg h]
    ring

lemma ell_add (φ : (chainMapComplex C D).ι → ZMod 2) (mX : Cfg (C.BasisAt (-1)))
    (z' : Cfg D.Qubit) (a b : Cfg (C.BasisAt (-1))) :
    (∑ v, mX v * (a + b) v + phiPair φ (a + b) z') =
      (∑ v, mX v * a v + phiPair φ a z') + (∑ v, mX v * b v + phiPair φ b z') := by
  rw [phiPair_add]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

lemma ell_single (φ : (chainMapComplex C D).ι → ZMod 2) (mX : Cfg (C.BasisAt (-1)))
    (z' : Cfg D.Qubit) (v : C.BasisAt (-1)) :
    (∑ w, mX w * (Pi.single v 1 : Cfg (C.BasisAt (-1))) w + phiPair φ (Pi.single v 1) z') =
      mX v + phiPair φ (Pi.single v 1) z' := by
  congr 1
  rw [Finset.sum_eq_single v]
  · simp
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, mul_zero]
  · simp

lemma Ssum_shift_v (φ : (chainMapComplex C D).ι → ZMod 2) (mX : Cfg (C.BasisAt (-1)))
    (zE : Cfg C.Qubit) (z' : Cfg D.Qubit) (v : C.BasisAt (-1)) :
    Ssum φ mX (zE + dQ C (Pi.single v 1)) z' =
      sgn2 (mX v + phiPair φ (Pi.single v 1) z') * Ssum φ mX zE z' := by
  simp only [Ssum]
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun x => x + Pi.single v 1) (fun x => x + Pi.single v 1) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hx' : dQ C x = zE + dQ C (Pi.single v 1) := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [dQ_add, hx', add_assoc, cfg_add_self, add_zero]
  · intro x hx
    have hx' : dQ C x = zE := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [dQ_add, hx']
  · intro x _
    show x + Pi.single v 1 + Pi.single v 1 = x
    rw [add_assoc, cfg_add_self, add_zero]
  · intro x _
    show x + Pi.single v 1 + Pi.single v 1 = x
    rw [add_assoc, cfg_add_self, add_zero]
  · intro x _
    have := sgn2_mul_self (mX v + phiPair φ (Pi.single v 1) z')
    rw [ell_add φ mX z' x (Pi.single v 1), ell_single,
      sgn2_add (∑ w, mX w * x w + phiPair φ x z') (mX v + phiPair φ (Pi.single v 1) z')]
    generalize sgn2 (∑ w, mX w * x w + phiPair φ x z') = A
    linear_combination (-A) * this


lemma phi_deg (φ : (chainMapComplex C D).ι → ZMod 2)
    (hφ : φ ∈ (chainMapComplex C D).degSubmodule (-1)) (x : C.ι) (y : D.ι)
    (h : φ (x, y) ≠ 0) : D.deg y + C.deg x = -1 := by
  by_contra hc
  apply h
  apply hφ (x, y)
  show D.deg y - -C.deg x ≠ -1
  omega

lemma phiPair_dw (φ : (chainMapComplex C D).ι → ZMod 2)
    (hφ : φ ∈ (chainMapComplex C D).cycles (-1)) (x : Cfg (C.BasisAt (-1))) (w : D.ι)
    (hw : D.deg w = -1) :
    phiPair φ x (D.toQ (D.cobdMap (D.basisVec w))) = ∑ c : C.Qubit, φ (c.1, w) * dQ C x c := by
  have hφ0 : (chainMapComplex C D).bdMap φ = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hφ).2
  have hdeg := (Submodule.mem_inf.mp hφ).1
  have hcm := ihom_cycle C.dual D φ hφ0
  have hent : ∀ v : C.BasisAt (-1), ∑ y : D.ι, D.bd w y * φ (v.1, y) =
      ∑ c : C.ι, φ (c, w) * C.bd v.1 c := by
    intro v
    exact congrFun (congrFun hcm w) v.1
  have h1 : ∀ v : C.BasisAt (-1), ∑ e' : D.Qubit, φ (v.1, e'.1) * D.bd w e'.1 =
      ∑ y : D.ι, D.bd w y * φ (v.1, y) := by
    intro v
    rw [sum_deg0 (C := D) (fun y => D.bd w y * φ (v.1, y)) (fun y hy => by
      by_cases h : φ (v.1, y) = 0
      · rw [h, mul_zero]
      · have := phi_deg φ hdeg v.1 y h
        rw [v.2] at this
        exact absurd (by omega) hy)]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    ring
  have h2 : ∀ v : C.BasisAt (-1), ∑ c : C.ι, φ (c, w) * C.bd v.1 c =
      ∑ c : C.Qubit, φ (c.1, w) * C.bd v.1 c.1 := by
    intro v
    rw [sum_deg0 (C := C) (fun c => φ (c, w) * C.bd v.1 c) (fun c hc => by
      by_cases h : φ (c, w) = 0
      · rw [h, zero_mul]
      · have := phi_deg φ hdeg c w h
        rw [hw] at this
        exact absurd (by omega) hc)]
  simp only [phiPair, toQ, cobd_basisVec]
  have h3 : ∀ v : C.BasisAt (-1), ∑ e' : D.Qubit, φ (v.1, e'.1) * x v * D.bd w e'.1 =
      x v * ∑ c : C.Qubit, φ (c.1, w) * C.bd v.1 c.1 := by
    intro v
    rw [← h2, ← hent, ← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    ring
  rw [Finset.sum_congr rfl (fun v _ => h3 v)]
  simp only [dQ, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun v _ => ?_))
  ring

lemma Ssum_shift_w (φ : (chainMapComplex C D).ι → ZMod 2)
    (hφ : φ ∈ (chainMapComplex C D).cycles (-1)) (mX : Cfg (C.BasisAt (-1)))
    (zE : Cfg C.Qubit) (z'' : Cfg D.Qubit) (w : D.ι) (hw : D.deg w = -1) :
    Ssum φ mX zE (z'' + D.toQ (D.cobdMap (D.basisVec w))) =
      sgn2 (∑ c : C.Qubit, φ (c.1, w) * zE c) * Ssum φ mX zE z'' := by
  simp only [Ssum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  have hx' : dQ C x = zE := (Finset.mem_filter.mp hx).2
  have e : phiPair φ x (z'' + D.toQ (D.cobdMap (D.basisVec w))) =
      phiPair φ x z'' + phiPair φ x (D.toQ (D.cobdMap (D.basisVec w))) := by
    simp only [phiPair, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [e, phiPair_dw φ hφ x w hw, hx', ← add_assoc, sgn2_add, mul_comm]

/-- Vectors orthogonal to all `(-1)`-cocycles are boundaries. -/
lemma perp_range (u : Cfg (C.BasisAt (-1)))
    (hu : ∀ c : Cfg (C.BasisAt (-1)), dQ C c = 0 → ∑ v, c v * u v = 0) :
    ∃ bC : Cfg C.Qubit, ∀ v : C.BasisAt (-1), ∑ e : C.Qubit, C.bd v.1 e.1 * bC e = u v := by
  set T : (C.Qubit → ZMod 2) →ₗ[ZMod 2] (C.BasisAt (-1) → ZMod 2) :=
    { toFun := fun b v => ∑ e : C.Qubit, C.bd v.1 e.1 * b e
      map_add' := fun a b => by
        funext v
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun t a => by
        funext v
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun _ _ => ?_)
        ring } with hT
  by_cases hmem : u ∈ LinearMap.range T
  · obtain ⟨bC, hbC⟩ := hmem
    exact ⟨bC, fun v => congrFun hbC v⟩
  · exfalso
    obtain ⟨f, hf, hfb⟩ := Submodule.exists_le_ker_of_notMem hmem
    set c : Cfg (C.BasisAt (-1)) := fun v => f (Pi.single v 1) with hc
    have hfexp : ∀ y : C.BasisAt (-1) → ZMod 2, f y = ∑ v, c v * y v := by
      intro y
      have hy : y = ∑ v, y v • (Pi.single v 1 : C.BasisAt (-1) → ZMod 2) := by
        funext x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single x]
        · simp
        · intro b _ hb
          rw [Pi.single_eq_of_ne (Ne.symm hb), mul_zero]
        · simp
      conv_lhs => rw [hy]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [map_smul, smul_eq_mul, mul_comm]
    have hcZ : dQ C c = 0 := by
      funext e
      have h1 : T (Pi.single e 1) ∈ LinearMap.range T := LinearMap.mem_range_self _ _
      have h2 := hfb h1
      rw [LinearMap.mem_ker, hfexp] at h2
      simp only [Pi.zero_apply, dQ]
      rw [← h2]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      simp only [hT, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single e]
      · simp only [Pi.single_eq_same, mul_one]
        ring
      · intro b _ hb
        rw [Pi.single_eq_of_ne hb, mul_zero]
      · simp
    apply hf
    rw [hfexp]
    exact hu c hcZ


lemma code_zcheck (ψ : State D.Qubit) (hψ : ψ ∈ D.codeSpace) (z' : Cfg D.Qubit) (h : ψ z' ≠ 0)
    (q : D.ι) (hq : D.deg q = 1) : dot (D.toQ (D.bdMap (D.basisVec q))) z' = 0 := by
  rw [codeSpace, mem_codeSpaceOf] at hψ
  obtain ⟨hZ, _⟩ := hψ
  have h1 := congrFun (hZ _ ⟨q, hq, rfl⟩) z'
  rw [zOp_mulVec'] at h1
  exact sgn2_eq_one (mul_right_cancel₀ h (h1.trans (one_mul _).symm))

lemma code_xcheck (ψ : State D.Qubit) (hψ : ψ ∈ D.codeSpace) (w : D.ι) (hw : D.deg w = -1)
    (z' : Cfg D.Qubit) : ψ (z' + D.toQ (D.cobdMap (D.basisVec w))) = ψ z' := by
  rw [codeSpace, mem_codeSpaceOf] at hψ
  obtain ⟨_, hX⟩ := hψ
  have h1 := congrFun (hX _ ⟨w, hw, rfl⟩) z'
  rw [xOp_mulVec'] at h1
  exact h1

lemma dot_sum_elim {A B : Type} [Fintype A] [Fintype B] (p : A → ZMod 2) (q : B → ZMod 2)
    (y : A ⊕ B → ZMod 2) :
    dot (Sum.elim p q) y = ∑ a, p a * y (Sum.inl a) + ∑ b, q b * y (Sum.inr b) := by
  simp only [dot, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

lemma Ssum_supp (φ : (chainMapComplex C D).ι → ZMod 2) (mX : Cfg (C.BasisAt (-1)))
    (zE : Cfg C.Qubit) (z' : Cfg D.Qubit) (h : Ssum φ mX zE z' ≠ 0) : ∃ x, dQ C x = zE := by
  by_contra hc
  push_neg at hc
  apply h
  simp only [Ssum]
  have : Finset.univ.filter (fun x : Cfg (C.BasisAt (-1)) => dQ C x = zE) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x _ hx
    exact hc x hx
  rw [this, Finset.sum_empty]

lemma dot_bd_dQ (hC : C.IsChainComplex) (p : C.ι) (x : Cfg (C.BasisAt (-1))) :
    ∑ e : C.Qubit, C.toQ (C.bdMap (C.basisVec p)) e * dQ C x e = 0 := by
  have hbd : ∀ v : C.BasisAt (-1), ∑ e : C.Qubit, C.bd v.1 e.1 * C.bd e.1 p = 0 := by
    intro v
    have h1 := congrFun (congrFun hC.2 v.1) p
    simp only [Matrix.mul_apply, Matrix.zero_apply] at h1
    rw [sum_deg0 (C := C) (fun z => C.bd v.1 z * C.bd z p) (fun z hz => by
      by_cases h : C.bd v.1 z = 0
      · rw [h, zero_mul]
      · have := hC.1 _ _ h
        rw [v.2] at this
        exact absurd (by omega) hz)] at h1
    exact h1
  simp only [toQ, bdMap, basisVec, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
    Matrix.col_apply, dQ, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun v _ => ?_)
  rw [← mul_zero (x v), ← hbd v, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  ring

lemma toQ_applyMap_single (φ : (chainMapComplex C D).ι → ZMod 2) (v : C.BasisAt (-1))
    (e' : D.Qubit) : D.toQ (applyMap φ (C.basisVec v.1)) e' = φ (v.1, e'.1) := by
  simp only [toQ, applyMap, toMap, basisVec]
  exact Matrix.mulVec_single_one _ _ |>.trans rfl |> congrFun <| e'.1

end Main

end CM9

open CM9 in
/-- **Lemma III.9** (The mapping cone code), arXiv:2609.02999v1, p. 15. -/
theorem solution (C D : F2Complex) (hC : C.IsChainComplex) (hD : D.IsChainComplex)
    (φ : (chainMapComplex C D).ι → ZMod 2) (hφ : φ ∈ (chainMapComplex C D).cycles (-1))
    (ψa : State (ClusterQ C)) (hψa : ψa ∈ clusterSpace C)
    (ψ : State D.Qubit) (hψ : ψ ∈ D.codeSpace) (mX : Cfg (C.BasisAt (-1))) :
    ∃ a b : C.Qubit ⊕ D.Qubit → ZMod 2, ∀ O ∈ mappingConeStabilizers C D φ,
      O *ᵥ (pauliOp a b *ᵥ measureAncX mX (surgeryCZ C D φ *ᵥ surgInit ψa ψ)) =
        pauliOp a b *ᵥ measureAncX mX (surgeryCZ C D φ *ᵥ surgInit ψa ψ) := by
  set Φ2 := measureAncX mX (surgeryCZ C D φ *ᵥ surgInit ψa ψ) with hΦ2def
  set K : ℂ := ((Real.sqrt 2 : ℂ)⁻¹) ^ Fintype.card (C.BasisAt (-1)) * ψa (Sum.elim 0 0) with hK
  have hΦ : ∀ y : Cfg (C.Qubit ⊕ D.Qubit), Φ2 y = K * ψ (fun e => y (Sum.inr e)) *
      Ssum φ mX (fun e => y (Sum.inl e)) (fun e => y (Sum.inr e)) := by
    intro y
    have := meas_eq φ ψa hψa ψ mX (fun e => y (Sum.inl e)) (fun e => y (Sum.inr e))
    have hy : Sum.elim (fun e => y (Sum.inl e)) (fun e => y (Sum.inr e)) = y := by
      funext q
      rcases q with e | e <;> rfl
    rw [hy] at this
    exact this
  by_cases hzero : ∀ y, Φ2 y = 0
  · refine ⟨0, 0, fun O _ => ?_⟩
    have h0 : Φ2 = 0 := funext hzero
    rw [h0, Matrix.mulVec_zero, Matrix.mulVec_zero]
  push_neg at hzero
  obtain ⟨y0, hy0⟩ := hzero
  set zE0 : Cfg C.Qubit := fun e => y0 (Sum.inl e) with hzE0
  set z0 : Cfg D.Qubit := fun e => y0 (Sum.inr e) with hz0
  rw [hΦ] at hy0
  have hψz0 : ψ z0 ≠ 0 := fun h => hy0 (by rw [h]; ring)
  have hS0 : Ssum φ mX zE0 z0 ≠ 0 := fun h => hy0 (by rw [h]; ring)
  obtain ⟨x0, hx0⟩ := Ssum_supp φ mX zE0 z0 hS0
  have hZs1 : ∀ a ∈ Finset.univ.filter (fun c : Cfg (C.BasisAt (-1)) => dQ C c = 0),
      ∀ b ∈ Finset.univ.filter (fun c : Cfg (C.BasisAt (-1)) => dQ C c = 0),
        a + b ∈ Finset.univ.filter (fun c : Cfg (C.BasisAt (-1)) => dQ C c = 0) := by
    intro a ha b hb
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [dQ_add, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2, add_zero]
  have hchar : ∀ c, dQ C c = 0 → ∑ v, mX v * c v + phiPair φ c z0 = 0 := by
    have hS : Ssum φ mX zE0 z0 = sgn2 (∑ v, mX v * x0 v + phiPair φ x0 z0) *
        ∑ c ∈ Finset.univ.filter (fun c : Cfg (C.BasisAt (-1)) => dQ C c = 0),
          sgn2 (∑ v, mX v * c v + phiPair φ c z0) := by
      unfold Ssum
      rw [reindex x0 zE0 hx0, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [ell_add, sgn2_add]
    rw [char_sum _ hZs1 cfg_add_self (fun c => ∑ v, mX v * c v + phiPair φ c z0)
      (ell_add φ mX z0)] at hS
    intro c hc
    by_contra hne
    apply hS0
    rw [hS, if_neg (fun h => hne (h c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩))), mul_zero]
  set u : Cfg (C.BasisAt (-1)) := fun v => mX v + phiPair φ (Pi.single v 1) z0 with hu
  have hu' : ∀ c : Cfg (C.BasisAt (-1)), dQ C c = 0 → ∑ v, c v * u v = 0 := by
    intro c hc
    rw [← hchar c hc]
    have e : ∀ v, c v * u v = mX v * c v + c v * phiPair φ (Pi.single v 1) z0 := by
      intro v
      simp only [hu]
      ring
    rw [Finset.sum_congr rfl (fun v _ => e v), Finset.sum_add_distrib]
    congr 1
    simp only [phiPair, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.sum_eq_single v]
    · refine Finset.sum_congr rfl (fun e _ => ?_)
      simp only [Pi.single_eq_same]
      ring
    · intro b _ hb
      refine Finset.sum_eq_zero (fun e _ => ?_)
      rw [Pi.single_eq_of_ne hb]
      ring
    · simp
  obtain ⟨bC, hbC⟩ := perp_range u hu'
  refine ⟨Sum.elim 0 z0, Sum.elim bC 0, fun O hO => ?_⟩
  have hΨ : ∀ y : Cfg (C.Qubit ⊕ D.Qubit),
      (pauliOp (Sum.elim 0 z0) (Sum.elim bC 0) *ᵥ Φ2) y =
        sgn2 (∑ e, bC e * y (Sum.inl e)) * (K * ψ (fun e => y (Sum.inr e) + z0 e) *
          Ssum φ mX (fun e => y (Sum.inl e)) (fun e => y (Sum.inr e) + z0 e)) := by
    intro y
    rw [pauli_apply', hΦ, dot_sum_elim]
    simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero, zero_mul,
      Finset.sum_const_zero]
  rcases hO with ⟨v, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨w, rfl⟩
  · funext y
    rw [mulVec_mul', xOp_mulVec', zOp_mulVec', hΨ, hΨ, dot_sum_elim]
    simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero, zero_mul,
      Finset.sum_const_zero, zero_add]
    have hfun : (fun e => y (Sum.inl e) + C.toQ (C.cobdMap (C.basisVec v.1)) e) =
        (fun e => y (Sum.inl e)) + dQ C (Pi.single v 1) := by
      rw [dQ_single]
      rfl
    have hA : ∑ x, D.toQ (applyMap φ (C.basisVec v.1)) x * y (Sum.inr x) =
        phiPair φ (Pi.single v 1) (fun e => y (Sum.inr e)) := by
      simp only [toQ_applyMap_single, phiPair]
      rw [Finset.sum_eq_single v]
      · simp
      · intro b _ hb
        refine Finset.sum_eq_zero (fun e _ => ?_)
        rw [Pi.single_eq_of_ne hb]
        ring
      · simp
    have hB : ∑ e, bC e * (y (Sum.inl e) + C.toQ (C.cobdMap (C.basisVec v.1)) e) =
        ∑ e, bC e * y (Sum.inl e) + u v := by
      rw [← hbC v]
      simp only [mul_add, Finset.sum_add_distrib, toQ, cobd_basisVec]
      congr 1
      refine Finset.sum_congr rfl (fun e _ => ?_)
      ring
    have hP : phiPair φ (Pi.single v 1) (fun e => y (Sum.inr e) + z0 e) =
        phiPair φ (Pi.single v 1) (fun e => y (Sum.inr e)) + phiPair φ (Pi.single v 1) z0 := by
      simp only [phiPair, mul_add, Finset.sum_add_distrib]
    rw [hA, hB, hfun, Ssum_shift_v, hP]
    simp only [hu]
    generalize phiPair φ (Pi.single v 1) (fun e => y (Sum.inr e)) = A
    generalize phiPair φ (Pi.single v 1) z0 = P0
    generalize ∑ e, bC e * y (Sum.inl e) = B
    generalize mX v = M
    have key : sgn2 A * sgn2 (B + (M + P0)) * sgn2 (M + (A + P0)) = sgn2 B := by
      rw [← sgn2_add, ← sgn2_add]
      congr 1
      linear_combination zmod2_add_self A + zmod2_add_self M + zmod2_add_self P0
    rw [← key]
    ring
  · funext y
    rw [zOp_mulVec', hΨ, dot_sum_elim]
    simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero, zero_mul,
      Finset.sum_const_zero]
    by_cases hS : Ssum φ mX (fun e => y (Sum.inl e)) (fun e => y (Sum.inr e) + z0 e) = 0
    · rw [hS]
      ring
    · obtain ⟨x, hx⟩ := Ssum_supp φ mX _ _ hS
      have h0 : ∑ e, C.toQ (C.bdMap (C.basisVec p)) e * y (Sum.inl e) = 0 := by
        rw [← dot_bd_dQ hC p x, hx]
      rw [h0, sgn2_zero, one_mul]
  · funext y
    rw [zOp_mulVec', hΨ, dot_sum_elim]
    simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add]
    by_cases hψ' : ψ (fun e => y (Sum.inr e) + z0 e) = 0
    · rw [hψ']
      ring
    · have h1 := code_zcheck ψ hψ _ hψ' q hq
      have h2 := code_zcheck ψ hψ z0 hψz0 q hq
      have h0 : ∑ e, D.toQ (D.bdMap (D.basisVec q)) e * y (Sum.inr e) = 0 := by
        simp only [dot] at h2
        simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib] at h1
        rw [h2, add_zero] at h1
        exact h1
      rw [h0, sgn2_zero, one_mul]
  · funext y
    rw [mulVec_mul', xOp_mulVec', zOp_mulVec', hΨ, hΨ, dot_sum_elim]
    simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero, zero_mul,
      Finset.sum_const_zero, zero_add]
    have hfun : (fun e => y (Sum.inr e) + D.toQ (D.cobdMap (D.basisVec w.1)) e + z0 e) =
        (fun e => y (Sum.inr e) + z0 e) + D.toQ (D.cobdMap (D.basisVec w.1)) := by
      funext e
      simp only [Pi.add_apply]
      ring
    rw [hfun, code_xcheck ψ hψ w.1 w.2, Ssum_shift_w φ hφ mX _ _ w.1 w.2]
    generalize ∑ c : C.Qubit, φ (c.1, w.1) * y (Sum.inl c) = W
    have := sgn2_mul_self W
    linear_combination (sgn2 (∑ e, bC e * y (Sum.inl e)) * (K * ψ (fun e => y (Sum.inr e) + z0 e) *
      Ssum φ mX (fun e => y (Sum.inl e)) (fun e => y (Sum.inr e) + z0 e))) * this
