-- Prove2me | solution 1 for DCPSim.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:08:37.571875+00:00
-- url     : https://prove2.me/submissions/6c36618c-b67a-4736-8497-884e65aa8da2

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab
import Theorems.hex_57.hex_4a.Thm_DCPSim_proposition_2
import Theorems.hex_33.hex_0e.Thm_DCPSim_proposition_D_1
import Theorems.hex_15.hex_cb.Thm_DCPSim_corollary_1
import Theorems.hex_c8.hex_ff.Thm_DCPSim_lemma_4

open DCPSim

namespace P2M_lemma5

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

lemma add_self_bits {n : ℕ} (z : Bits n) : z + z = 0 := by
  funext i
  have h : ∀ t : ZMod 2, t + t = 0 := by decide
  simpa using h (z i)

lemma Xs_mulVec {n : ℕ} (m : Bits n) (ψ : Bits n → ℂ) (y : Bits n) :
    (Xs m).mulVec ψ y = ψ (y + m) := by
  unfold Xs
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (y + m)]
  · have h : y = y + m + m := by rw [add_assoc, add_self_bits, add_zero]
    rw [if_pos h, one_mul]
  · intro x _ hx
    have h : ¬ y = x + m := by
      intro h
      apply hx
      rw [h, add_assoc, add_self_bits, add_zero]
    rw [if_neg h, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma omega8_prim : IsPrimitiveRoot ω8 8 := by
  have h := Complex.isPrimitiveRoot_exp 8 (by norm_num)
  have e : ω8 = Complex.exp (2 * Real.pi * Complex.I / (8 : ℕ)) := by
    unfold ω8
    congr 1
    push_cast
    ring
  rw [e]
  exact h

lemma norm_ω8 : ‖ω8‖ = 1 := by
  unfold ω8
  have : (Real.pi / 4 * Complex.I : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma norm_w8 (a : ZMod 8) : ‖w8 a‖ = 1 := by
  unfold w8
  rw [norm_pow, norm_ω8, one_pow]

/-- `π(U)` is the `X` part of a normal form of the DCP operator `U`. -/
lemma piX_spec {n : ℕ} (U : Mat n) (hU : IsDCP U) :
    ∃ (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)),
      IsSymZD M ∧ U = nfOp k s M (piX U) := by
  obtain ⟨p, hp, _⟩ := proposition_2 U hU
  have hex : ∃ x : Bits n, ∃ (k : ZMod 8) (s : Fin n → ZMod 4)
      (M : Matrix (Fin n) (Fin n) (ZMod 2)), IsSymZD M ∧ U = nfOp k s M x :=
    ⟨p.2.2.2, p.1, p.2.1, p.2.2.1, hp.1, hp.2⟩
  exact Classical.epsilon_spec hex

lemma piX_eq {n : ℕ} (U : Mat n) (hU : IsDCP U) (k : ZMod 8) (s : Fin n → ZMod 4)
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) (x : Bits n) (hM : IsSymZD M)
    (h : U = nfOp k s M x) : piX U = x := by
  obtain ⟨k', s', M', hM', h'⟩ := piX_spec U hU
  obtain ⟨p, _, huniq⟩ := proposition_2 U hU
  have e1 := huniq (k', s', M', piX U) ⟨hM', h'⟩
  have e2 := huniq (k, s, M, x) ⟨hM, h⟩
  exact congrArg (fun p : ZMod 8 × (Fin n → ZMod 4) × Matrix (Fin n) (Fin n) (ZMod 2) × Bits n =>
    p.2.2.2) (e1.trans e2.symm)

lemma isSymZD_add {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) (ZMod 2)} (h₁ : IsSymZD M₁)
    (h₂ : IsSymZD M₂) : IsSymZD (M₁ + M₂) :=
  ⟨h₁.1.add h₂.1, fun i => by rw [Matrix.add_apply, h₁.2 i, h₂.2 i, add_zero]⟩

/-- `π` is additive on DCP operators (Proposition D.1). -/
lemma piX_mul {n : ℕ} (U V : Mat n) (hU : IsDCP U) (hV : IsDCP V) (hUV : IsDCP (U * V)) :
    piX (U * V) = piX U + piX V := by
  obtain ⟨k₁, s₁, M₁, hM₁, h₁⟩ := piX_spec U hU
  obtain ⟨k₂, s₂, M₂, hM₂, h₂⟩ := piX_spec V hV
  have hprod := ((proposition_D_1 (n := n)).2 k₁ k₂ s₁ s₂ M₁ M₂ (piX U) (piX V) hM₁ hM₂).1
  have e : U * V = nfOp (k₁ + k₂ + 2 * ((phiSM s₂ M₂ (piX U)).val : ZMod 8))
      (fun i => s₁ i + s₂ i * (1 - 2 * bitCast ((piX U) i)) + 2 * bitCast ((M₂.mulVec (piX U)) i))
      (M₁ + M₂) (piX U + piX V) := by
    conv_lhs => rw [h₁, h₂]
    exact hprod
  exact piX_eq (U * V) hUV _ _ _ _ (isSymZD_add hM₁ hM₂) e

lemma Dsm_mulVec {n : ℕ} (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hM : IsSymZD M) (φ : Bits n → ℂ) (y : Bits n) :
    (Dsm s M).mulVec φ y = Complex.I ^ (phiSM s M y).val * φ y := by
  have hD := (proposition_D_1 (n := n)).1 s M hM
  have hentry : ∀ v, Dsm s M y v = if y = v then Complex.I ^ (phiSM s M v).val else 0 := by
    intro v
    have h1 := congrFun (hD v) y
    simp only [ket, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.smul_apply, smul_eq_mul] at h1
    exact h1
  simp only [Matrix.mulVec, dotProduct, hentry, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-- The action of a normal form on a vector. -/
lemma nfOp_mulVec {n : ℕ} (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hM : IsSymZD M) (x : Bits n) (ψ : Bits n → ℂ) (y : Bits n) :
    (nfOp k s M x).mulVec ψ y = w8 k * (Complex.I ^ (phiSM s M y).val * ψ (y + x)) := by
  unfold nfOp
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul, Dsm_mulVec s M hM,
    Xs_mulVec]


lemma mulVec_ket_apply {n : ℕ} (A : Mat n) (z y : Bits n) : A.mulVec (ket z) y = A y z := by
  simp [ket, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- A DCP operator with trivial `X` part is diagonal. -/
lemma isDiag_of_piX_zero {n : ℕ} (U : Mat n) (hU : IsDCP U) (h0 : piX U = 0) : U.IsDiag := by
  obtain ⟨k, s, M, hM, hform⟩ := piX_spec U hU
  intro y z hyz
  have h1 := nfOp_mulVec k s M hM (piX U) (ket z) y
  rw [← hform, mulVec_ket_apply, h0, add_zero] at h1
  rw [h1]
  simp [ket, Pi.single_apply, hyz]

/-- The image of a basis vector under a normal form. -/
lemma nfOp_ket {n : ℕ} (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hM : IsSymZD M) (w x : Bits n) :
    (nfOp k s M w).mulVec (ket x) =
      (w8 k * Complex.I ^ (phiSM s M (x + w)).val) • ket (x + w) := by
  funext y
  rw [nfOp_mulVec k s M hM, Pi.smul_apply, smul_eq_mul]
  by_cases hy : y = x + w
  · subst hy
    simp [ket, Pi.single_apply, add_assoc, add_self_bits, mul_assoc]
  · have h1 : ¬ y + w = x := by
      intro h
      apply hy
      rw [← h, add_assoc, add_self_bits, add_zero]
    simp [ket, Pi.single_apply, h1, hy]

end P2M_lemma5

open P2M_lemma5

/-- arXiv:2610.06811v1, Lemma 5, p. 12. Let `G ≤ D_n`. For every `x ∈ Σ_Δ(G)` there is an atomic
state `ψ_x ∈ Fix(G)` with support `x + X(G)`; it is unique up to global phase among the atomic
states of `Fix(G)` whose support contains `x`. -/
theorem solution {n : ℕ} (G : Subgroup (Mat n)ˣ) (hG : G ≤ DCPGroup n) (x : Bits n)
    (hx : x ∈ SigmaDelta G) :
    ∃ ψx : Bits n → ℂ, IsAtomic G ψx ∧ supp ψx = {y | y - x ∈ XG G} ∧
      ∀ φ : Bits n → ℂ, IsAtomic G φ → x ∈ supp φ → ∃ l : ℂ, ‖l‖ = 1 ∧ φ = l • ψx := by
  classical
  have hdcp : ∀ g ∈ G, IsDCP (g : Mat n) := fun g hg => ⟨g, hG hg, rfl⟩
  have hpi1 : piX ((1 : (Mat n)ˣ) : Mat n) = 0 := by
    have h := piX_mul ((1 : (Mat n)ˣ) : Mat n) ((1 : (Mat n)ˣ) : Mat n) (hdcp 1 G.one_mem)
      (hdcp 1 G.one_mem) (by rw [← Units.val_mul]; exact hdcp _ (G.mul_mem G.one_mem G.one_mem))
    rw [← Units.val_mul, mul_one] at h
    have h2 : piX ((1 : (Mat n)ˣ) : Mat n) + piX ((1 : (Mat n)ˣ) : Mat n) =
        piX ((1 : (Mat n)ˣ) : Mat n) + 0 := by
      rw [add_zero]; exact h.symm
    exact (add_left_cancel h2)
  have hpimul : ∀ g ∈ G, ∀ h ∈ G, piX ((g * h : (Mat n)ˣ) : Mat n) =
      piX (g : Mat n) + piX (h : Mat n) := by
    intro g hg h hh
    rw [Units.val_mul]
    exact piX_mul _ _ (hdcp g hg) (hdcp h hh)
      (by rw [← Units.val_mul]; exact hdcp _ (G.mul_mem hg hh))
  have hpiinv : ∀ g ∈ G, piX ((g⁻¹ : (Mat n)ˣ) : Mat n) = piX (g : Mat n) := by
    intro g hg
    have h := hpimul g hg g⁻¹ (G.inv_mem hg)
    rw [mul_inv_cancel, hpi1] at h
    calc piX ((g⁻¹ : (Mat n)ˣ) : Mat n)
        = piX ((g⁻¹ : (Mat n)ˣ) : Mat n) + (piX (g : Mat n) + piX (g : Mat n)) := by
          rw [add_self_bits, add_zero]
      _ = (piX (g : Mat n) + piX ((g⁻¹ : (Mat n)ˣ) : Mat n)) + piX (g : Mat n) := by abel
      _ = piX (g : Mat n) := by rw [← h, zero_add]
  have hlift : ∀ v ∈ XG G, ∃ g ∈ G, piX (g : Mat n) = v := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨g, hg, rfl⟩ := hx
        exact ⟨g, hg, rfl⟩
    | zero => exact ⟨1, G.one_mem, hpi1⟩
    | add x y _ _ hx hy =>
        obtain ⟨g, hg, rfl⟩ := hx
        obtain ⟨h, hh, rfl⟩ := hy
        exact ⟨g * h, G.mul_mem hg hh, hpimul g hg h hh⟩
    | smul a x _ hx =>
        obtain ⟨g, hg, rfl⟩ := hx
        rcases zmod2_cases a with rfl | rfl
        · exact ⟨1, G.one_mem, by rw [zero_smul]; exact hpi1⟩
        · exact ⟨g, hg, by rw [one_smul]⟩
  choose! gl hgl hglpi using hlift
  -- the image of `|x⟩` under a lift
  have hgket : ∀ v ∈ XG G, ∃ c : ℂ, ‖c‖ = 1 ∧ (gl v : Mat n).mulVec (ket x) = c • ket (x + v) := by
    intro v hv
    obtain ⟨k, s, M, hM, hform⟩ := piX_spec (gl v : Mat n) (hdcp _ (hgl v hv))
    refine ⟨w8 k * Complex.I ^ (phiSM s M (x + piX (gl v : Mat n))).val, ?_, ?_⟩
    · rw [norm_mul, norm_w8, norm_pow, Complex.norm_I, one_pow, one_mul]
    · rw [hform, nfOp_ket k s M hM, ← hform, hglpi v hv]
  choose! c hcnorm hcket using hgket
  set F : Finset (Bits n) := Finset.univ.filter (· ∈ XG G) with hF
  have hF0 : (0 : Bits n) ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (XG G).zero_mem⟩
  have hNpos : 0 < F.card := Finset.card_pos.mpr ⟨0, hF0⟩
  have hsqN : (0 : ℝ) < Real.sqrt (F.card : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hNpos)
  set ψx : Bits n → ℂ := ((Real.sqrt (F.card : ℝ))⁻¹ : ℂ) •
    ∑ v ∈ F, (gl v : Mat n).mulVec (ket x) with hψxdef
  -- explicit amplitudes
  have hψx : ∀ y, ψx y = if y - x ∈ XG G then ((Real.sqrt (F.card : ℝ))⁻¹ : ℂ) * c (y - x)
      else 0 := by
    intro y
    have e1 : ∑ v ∈ F, (gl v : Mat n).mulVec (ket x) = ∑ v ∈ F, c v • ket (x + v) :=
      Finset.sum_congr rfl fun v hv => hcket v (Finset.mem_filter.mp hv).2
    rw [hψxdef, e1, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [Pi.smul_apply, smul_eq_mul, ket, Pi.single_apply]
    have e2 : ∀ v, (y = x + v) ↔ (v = y - x) := by
      intro v
      constructor
      · intro h; rw [h]; abel
      · intro h; rw [h]; abel
    simp only [e2, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    by_cases hyx : y - x ∈ XG G
    · rw [if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx⟩), if_pos hyx]
    · rw [if_neg (fun h => hyx (Finset.mem_filter.mp h).2), if_neg hyx, mul_zero]
  -- support
  have hsupp : supp ψx = {y | y - x ∈ XG G} := by
    ext y
    simp only [supp, Set.mem_ofPred_eq, hψx]
    constructor
    · intro h
      by_contra hyx
      exact h (if_neg hyx)
    · intro hyx
      rw [if_pos hyx]
      apply mul_ne_zero
      · exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hsqN.ne')
      · intro h0
        have := hcnorm (y - x) hyx
        rw [h0, norm_zero] at this
        exact zero_ne_one this
  -- unit norm
  have hunit : IsUnitVec ψx := by
    unfold IsUnitVec vnorm
    have e1 : ∀ y, ‖ψx y‖ ^ 2 = if y - x ∈ XG G then ((F.card : ℝ))⁻¹ else 0 := by
      intro y
      rw [hψx y]
      split_ifs with hyx
      · rw [norm_mul, hcnorm (y - x) hyx, mul_one, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hsqN.le, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      · simp
    simp only [e1]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun y : Bits n => y - x ∈ XG G)).card = F.card := by
      apply Finset.card_nbij' (fun y => y - x) (fun v => v + x)
      · intro y hy
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
        rw [hF]
        simpa using hy
      · intro v hv
        rw [hF] at hv
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
        simpa using hv
      · intro y _
        simp
      · intro v _
        simp
    rw [hcard, mul_inv_cancel₀ (by exact_mod_cast hNpos.ne'), Real.sqrt_one]
  -- invariance under `G`
  have hfix : ψx ∈ FixG G := by
    intro U hU
    obtain ⟨h, hh, rfl⟩ := hU
    have hπh : piX (h : Mat n) ∈ XG G := Submodule.subset_span ⟨h, hh, rfl⟩
    -- the key identity `h g_v |x⟩ = g_{v + π(h)} |x⟩`
    have hkey : ∀ v ∈ XG G, (h : Mat n).mulVec ((gl v : Mat n).mulVec (ket x)) =
        (gl (v + piX (h : Mat n)) : Mat n).mulVec (ket x) := by
      intro v hv
      set w := v + piX (h : Mat n) with hw
      have hwX : w ∈ XG G := (XG G).add_mem hv hπh
      set δ : (Mat n)ˣ := h * gl v * (gl w)⁻¹ with hδ
      have hδG : δ ∈ G := G.mul_mem (G.mul_mem hh (hgl v hv)) (G.inv_mem (hgl w hwX))
      have hδpi : piX (δ : Mat n) = 0 := by
        rw [hδ, hpimul _ (G.mul_mem hh (hgl v hv)) _ (G.inv_mem (hgl w hwX)),
          hpimul _ hh _ (hgl v hv), hpiinv _ (hgl w hwX), hglpi v hv, hglpi w hwX, hw]
        calc piX (h : Mat n) + v + (v + piX (h : Mat n))
            = (v + v) + (piX (h : Mat n) + piX (h : Mat n)) := by abel
          _ = 0 := by rw [add_self_bits, add_self_bits, add_zero]
      have hδdiag : (δ : Mat n).IsDiag := isDiag_of_piX_zero _ (hdcp δ hδG) hδpi
      have hδΔ : δ ∈ DeltaG G := ⟨hδG, Subgroup.subset_closure hδdiag⟩
      have hxw : x + w ∈ SigmaDelta G := corollary_1 G hG x hx w hwX
      have hprod : (h : Mat n) * (gl v : Mat n) = (δ : Mat n) * (gl w : Mat n) := by
        rw [← Units.val_mul, ← Units.val_mul, hδ, inv_mul_cancel_right]
      rw [Matrix.mulVec_mulVec, hprod, ← Matrix.mulVec_mulVec, hcket w hwX, Matrix.mulVec_smul,
        hxw δ hδΔ]
    show (h : Mat n).mulVec ψx = ψx
    rw [hψxdef, Matrix.mulVec_smul, Matrix.mulVec_sum]
    congr 1
    rw [Finset.sum_congr rfl fun v hv => hkey v (Finset.mem_filter.mp hv).2]
    apply Finset.sum_nbij' (fun v => v + piX (h : Mat n)) (fun v => v + piX (h : Mat n))
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (XG G).add_mem (Finset.mem_filter.mp hv).2 hπh⟩
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (XG G).add_mem (Finset.mem_filter.mp hv).2 hπh⟩
    · intro v _
      rw [add_assoc, add_self_bits, add_zero]
    · intro v _
      rw [add_assoc, add_self_bits, add_zero]
    · intro v _
      rfl
  have hatom : IsAtomic G ψx := ⟨hfix, hunit, x, hsupp⟩
  refine ⟨ψx, hatom, hsupp, ?_⟩
  intro φ hφ hxφ
  have hxψ : x ∈ supp ψx := by
    rw [hsupp]
    simp
  exact lemma_4 G hG ψx φ hatom hφ ⟨x, hxψ, hxφ⟩
