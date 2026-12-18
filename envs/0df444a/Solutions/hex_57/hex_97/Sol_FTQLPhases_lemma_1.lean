-- Prove2me | solution 1 for FTQLPhases.lemma_1
-- status  : ACCEPTED   (disprove)
-- author  : @wurtle
-- created : 2026-12-18T09:02:22.523809+00:00
-- url     : https://prove2.me/submissions/2358d7d1-0887-466d-917d-14d0fa6032ba

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_cb.hex_0a.Def_FTQLPhases_Noise
import Definitions.hex_21.hex_28.Def_FTQLPhases_Circuits
import Definitions.hex_ff.hex_02.Def_FTQLPhases_Phases

open Matrix FTQLPhases
open scoped ComplexOrder

namespace L1Dis

section Chan

variable {a b c : Type} [Fintype a] [Fintype b] [Fintype c]
  [DecidableEq a] [DecidableEq b] [DecidableEq c]

/-- Composition of two Kraus channels. -/
def compQ (N₁ : WildeQIT.QChannel b c) (N₂ : WildeQIT.QChannel a b) :
    WildeQIT.QChannel a c where
  ι := N₁.ι × N₂.ι
  K := fun p => N₁.K p.1 * N₂.K p.2
  complete := by
    show ∑ p : N₁.ι × N₂.ι, (N₁.K p.1 * N₂.K p.2)ᴴ * (N₁.K p.1 * N₂.K p.2) = 1
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h : ∀ j, ∑ i, (N₁.K i * N₂.K j)ᴴ * (N₁.K i * N₂.K j) = (N₂.K j)ᴴ * N₂.K j := by
      intro j
      have : ∀ i, (N₁.K i * N₂.K j)ᴴ * (N₁.K i * N₂.K j)
          = (N₂.K j)ᴴ * ((N₁.K i)ᴴ * N₁.K i) * N₂.K j := by
        intro i
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      simp only [this]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, N₁.complete, Matrix.mul_one]
    simp only [h]
    exact N₂.complete

theorem compQ_apply (N₁ : WildeQIT.QChannel b c) (N₂ : WildeQIT.QChannel a b) (X : Matrix a a ℂ) :
    (compQ N₁ N₂).apply X = N₁.apply (N₂.apply X) := by
  show ∑ p : N₁.ι × N₂.ι, (N₁.K p.1 * N₂.K p.2) * X * (N₁.K p.1 * N₂.K p.2)ᴴ = _
  simp only [WildeQIT.QChannel.apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [conjTranspose_mul, Matrix.mul_assoc]

theorem isChannel_comp {f g : Matrix a a ℂ → Matrix a a ℂ} (hf : IsChannel f) (hg : IsChannel g) :
    IsChannel (f ∘ g) := by
  obtain ⟨N₁, h₁⟩ := hf
  obtain ⟨N₂, h₂⟩ := hg
  exact ⟨compQ N₁ N₂, fun X => by simp [compQ_apply, h₁, h₂]⟩

theorem QChannel_apply_zero (N : WildeQIT.QChannel a b) : N.apply 0 = 0 := by
  simp [WildeQIT.QChannel.apply]

theorem QChannel_trace (N : WildeQIT.QChannel a b) (X : Matrix a a ℂ) :
    (N.apply X).trace = X.trace := by
  simp only [WildeQIT.QChannel.apply, Matrix.trace_sum]
  have : ∀ i, (N.K i * X * (N.K i)ᴴ).trace = ((N.K i)ᴴ * N.K i * X).trace := by
    intro i
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp only [this, ← Matrix.trace_sum, ← Matrix.sum_mul, N.complete, Matrix.one_mul]

theorem QChannel_posSemidef (N : WildeQIT.QChannel a b) {X : Matrix a a ℂ} (hX : X.PosSemidef) :
    (N.apply X).PosSemidef := by
  unfold WildeQIT.QChannel.apply
  exact Matrix.posSemidef_sum _ fun i _ => hX.mul_mul_conjTranspose_same (N.K i)

theorem isChannel_zero {f : Matrix a a ℂ → Matrix b b ℂ} (hf : IsChannel f) : f 0 = 0 := by
  obtain ⟨N, h⟩ := hf
  rw [← h]; exact QChannel_apply_zero N

theorem isChannel_trace {f : Matrix a a ℂ → Matrix b b ℂ} (hf : IsChannel f) (X : Matrix a a ℂ) :
    (f X).trace = X.trace := by
  obtain ⟨N, h⟩ := hf
  rw [← h]; exact QChannel_trace N X

theorem isChannel_psd {f : Matrix a a ℂ → Matrix b b ℂ} (hf : IsChannel f) {X : Matrix a a ℂ}
    (hX : X.PosSemidef) : (f X).PosSemidef := by
  obtain ⟨N, h⟩ := hf
  rw [← h]; exact QChannel_posSemidef N hX

/-- The replacement channel `X ↦ Tr(X) |e⟩⟨e|`. -/
def repQ (e : a) : WildeQIT.QChannel a a where
  ι := a
  K := fun x => Matrix.single e x 1
  complete := by
    have : ∀ x : a, (Matrix.single e x (1 : ℂ))ᴴ * Matrix.single e x 1 = Matrix.single x x 1 := by
      intro x
      rw [conjTranspose_single, star_one, single_mul_single_same, mul_one]
    simp only [this]
    ext i j
    rw [Matrix.sum_apply, Matrix.one_apply]
    simp only [Matrix.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [if_neg]; rintro ⟨rfl, rfl⟩; exact hij rfl

theorem repQ_apply (e : a) (X : Matrix a a ℂ) :
    (repQ e).apply X = X.trace • Matrix.single e e 1 := by
  have : ∀ x : a, Matrix.single e x (1 : ℂ) * X * (Matrix.single e x 1)ᴴ
      = Matrix.single e e (X x x) := by
    intro x
    rw [conjTranspose_single, star_one, single_mul_mul_single, one_mul, mul_one]
  show ∑ x : a, Matrix.single e x (1 : ℂ) * X * (Matrix.single e x 1)ᴴ = _
  simp only [this]
  ext i j
  rw [Matrix.sum_apply, Matrix.smul_apply]
  simp only [Matrix.single_apply, Matrix.trace, Matrix.diag, smul_eq_mul]
  by_cases h : e = i ∧ e = j
  · simp [h]
  · simp [h]

/-- The trace map into a one-dimensional space. -/
def trQ : WildeQIT.QChannel a Unit where
  ι := a
  K := fun x => Matrix.of fun _ j => if j = x then (1 : ℂ) else 0
  complete := by
    ext i j
    rw [Matrix.sum_apply, Matrix.one_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Finset.univ_unique, Finset.sum_singleton]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : i = x
      · subst hx; simp [Ne.symm hij, hij]
      · simp [hx]

/-- The identity channel. -/
def idQ : WildeQIT.QChannel a a where
  ι := Unit
  K := fun _ => 1
  complete := by simp

theorem idQ_apply (X : Matrix a a ℂ) : (idQ).apply X = X := by
  show ∑ _u : Unit, (1 : Matrix a a ℂ) * X * (1 : Matrix a a ℂ)ᴴ = X
  simp

theorem isChannel_id : IsChannel (id : Matrix a a ℂ → Matrix a a ℂ) :=
  ⟨idQ, fun X => idQ_apply X⟩

end Chan


/-! ## The concrete family -/

/-- The `k`-th system: `k + 1` qubits. -/
abbrev Vf (k : ℕ) : Type := Fin (k + 1)

def e0 (k : ℕ) : Cfg (Vf k) 2 := fun _ => 0

def f0 (k : ℕ) : Cfg (Vf k) 2 := fun q => if q = 0 then 1 else 0

theorem e0_ne_f0 (k : ℕ) : e0 k ≠ f0 k := by
  intro h
  have := congrFun h 0
  simp [e0, f0] at this

noncomputable def δ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)

theorem δ_pos (k : ℕ) : 0 < δ k := by unfold δ; positivity

/-- `ρ₀ = |e⟩⟨e|`. -/
def rho0 (k : ℕ) : Op (Vf k) 2 := Matrix.single (e0 k) (e0 k) 1

/-- The operator `ρ₀ + δ (|e⟩⟨e| − |f⟩⟨f|)`: trace one, not positive semidefinite. -/
noncomputable def bad (k : ℕ) : Op (Vf k) 2 :=
  rho0 k + ((δ k : ℝ) : ℂ) • (Matrix.single (e0 k) (e0 k) 1 - Matrix.single (f0 k) (f0 k) 1)

/-- The first gate: constant, outputs `bad`. -/
noncomputable def g1 (k : ℕ) : SupOp (Cfg (Vf k) 2) (Cfg (Vf k) 2) := fun _ => bad k

open Classical in
/-- The second gate: identity on positive semidefinite inputs, `0` otherwise. -/
noncomputable def g2 (k : ℕ) : SupOp (Cfg (Vf k) 2) (Cfg (Vf k) 2) :=
  fun X => if X.PosSemidef then X else 0

def lc (k : ℕ) (g : SupOp (Cfg (Vf k) 2) (Cfg (Vf k) 2)) : LCCircuit (Vf k) 2 1 :=
  ⟨fun _ => 1, fun _ _ => ∅, fun _ _ => g⟩

def blk (k : ℕ) (g : SupOp (Cfg (Vf k) 2) (Cfg (Vf k) 2)) : Block (Vf k) 2 := ⟨1, lc k g, none⟩

def circ (k : ℕ) (g : SupOp (Cfg (Vf k) 2) (Cfg (Vf k) 2)) : QLCircuit (Vf k) 2 :=
  ⟨1, fun _ => blk k g⟩

theorem lc_apply (k : ℕ) (g : SupOp (Cfg (Vf k) 2) (Cfg (Vf k) 2)) (X : Op (Vf k) 2) :
    (lc k g).apply X = g X := by
  simp [LCCircuit.apply, LCCircuit.layer, lc, compAll, List.ofFn_succ]

theorem lc_noisy (k : ℕ) (g : SupOp (Cfg (Vf k) 2) (Cfg (Vf k) 2))
    (N : Fin (1 + 1) → SupOp (Cfg (Vf k) 2) (Cfg (Vf k) 2)) (X : Op (Vf k) 2) :
    (lc k g).noisy N X = N 1 (g (N 0 X)) := by
  simp [LCCircuit.noisy, LCCircuit.layer, lc, compAll, List.ofFn_succ]

theorem circ_apply (k : ℕ) (g : SupOp (Cfg (Vf k) 2) (Cfg (Vf k) 2)) (X : Op (Vf k) 2) :
    (circ k g).apply X = g X := by
  simp [QLCircuit.apply, circ, blk, Block.apply, Block.mfApply, compAll, List.ofFn_succ, lc_apply]

theorem circ_noisy (k : ℕ) (g : SupOp (Cfg (Vf k) 2) (Cfg (Vf k) 2)) (N : (circ k g).Noise)
    (X : Op (Vf k) 2) :
    (circ k g).noisy N X = (N (0 : Fin 1)).1 (1 : Fin 2) (g ((N (0 : Fin 1)).1 (0 : Fin 2) X)) := by
  simp only [QLCircuit.noisy, compAll, List.ofFn_succ, List.ofFn_zero, Function.comp_apply, id]
  exact lc_noisy k g (N (0 : Fin 1)).1 X

/-- A default noise datum for the measurement-feedback part. -/
noncomputable def inhab {W : Type} [Fintype W] [DecidableEq W] {d : ℕ} [NeZero d] :
    (o : Option (MFCircuit W d)) → Block.MFNoise o
  | none => ()
  | some _ => ((fun _ => 0), (fun _ => id))

/-- The noise of the composite: a reset `X ↦ Tr(X) ρ₀` right after the first gate, all other
layers noiseless. -/
noncomputable def nstar (k : ℕ) : ((circ k (g2 k)).comp (circ k (g1 k))).Noise :=
  fun a => (fun i => if (a : ℕ) = 0 ∧ (i : ℕ) = 1 then (repQ (e0 k)).apply else id, inhab _)

theorem comp_apply (k : ℕ) (X : Op (Vf k) 2) :
    ((circ k (g2 k)).comp (circ k (g1 k))).apply X = g2 k (g1 k X) := by
  simp only [QLCircuit.apply, QLCircuit.comp, compAll, List.ofFn_succ, List.ofFn_zero,
    Function.comp_apply, id]
  rfl

theorem comp_noisy (k : ℕ) (X : Op (Vf k) 2) :
    ((circ k (g2 k)).comp (circ k (g1 k))).noisy (nstar k) X
      = g2 k ((repQ (e0 k)).apply (g1 k X)) := by
  simp only [QLCircuit.noisy, QLCircuit.comp, compAll, List.ofFn_succ, List.ofFn_zero,
    Function.comp_apply, id]
  rfl


/-! ## Facts about `ρ₀` and `bad` -/

open scoped MatrixOrder

theorem single_psd (k : ℕ) (x : Cfg (Vf k) 2) : (Matrix.single x x (1 : ℂ)).PosSemidef := by
  rw [← diagonal_single]
  refine Matrix.PosSemidef.diagonal (fun y => ?_)
  by_cases h : y = x
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem rho0_psd (k : ℕ) : (rho0 k).PosSemidef := single_psd k (e0 k)

theorem rho0_trace (k : ℕ) : (rho0 k).trace = 1 := by
  simp [rho0, Matrix.trace_single_eq_same]

theorem isState_rho0 (k : ℕ) : IsState (rho0 k) := ⟨rho0_psd k, rho0_trace k⟩

theorem bad_ff (k : ℕ) : bad k (f0 k) (f0 k) = -((δ k : ℝ) : ℂ) := by
  have hne : e0 k ≠ f0 k := e0_ne_f0 k
  simp [bad, rho0, Matrix.single_apply, hne]

theorem bad_not_psd (k : ℕ) : ¬ (bad k).PosSemidef := by
  intro h
  have h1 := h.diag_nonneg (i := f0 k)
  rw [bad_ff] at h1
  have h2 : (0 : ℂ) ≤ ((-(δ k) : ℝ) : ℂ) := by push_cast; exact h1
  rw [Complex.zero_le_real] at h2
  linarith [δ_pos k]

theorem bad_trace (k : ℕ) : (bad k).trace = 1 := by
  simp [bad, rho0, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub,
    Matrix.trace_single_eq_same]

theorem rep_bad (k : ℕ) : (repQ (e0 k)).apply (bad k) = rho0 k := by
  rw [repQ_apply, bad_trace, one_smul]; rfl

theorem g2_rho0 (k : ℕ) : g2 k (rho0 k) = rho0 k := by
  simp only [g2]; rw [if_pos (rho0_psd k)]

theorem g2_bad (k : ℕ) : g2 k (bad k) = 0 := by
  simp only [g2]; rw [if_neg (bad_not_psd k)]

theorem g2_of_psd (k : ℕ) {X : Op (Vf k) 2} (hX : X.PosSemidef) : g2 k X = X := by
  simp only [g2]; rw [if_pos hX]

theorem tn_psd {n : Type} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    WildeQIT.traceNorm X = X.trace.re := by
  unfold WildeQIT.traceNorm
  rw [hX.isHermitian.eq, CFC.sqrt_mul_self X hX.nonneg]

theorem tn_zero {n : Type} [Fintype n] [DecidableEq n] :
    WildeQIT.traceNorm (0 : Matrix n n ℂ) = 0 := by
  rw [tn_psd Matrix.PosSemidef.zero]; simp

theorem tn_rho0 (k : ℕ) : WildeQIT.traceNorm (rho0 k) = 1 := by
  rw [tn_psd (rho0_psd k), rho0_trace]; simp

theorem tn_bad_sub (k : ℕ) : WildeQIT.traceNorm (bad k - rho0 k) = 2 * δ k := by
  set Pe : Op (Vf k) 2 := Matrix.single (e0 k) (e0 k) 1 with hPe
  set Pf : Op (Vf k) 2 := Matrix.single (f0 k) (f0 k) 1 with hPf
  have hne : e0 k ≠ f0 k := e0_ne_f0 k
  have hee : Pe * Pe = Pe := by rw [hPe, single_mul_single_same, mul_one]
  have hff : Pf * Pf = Pf := by rw [hPf, single_mul_single_same, mul_one]
  have hef : Pe * Pf = 0 := by rw [hPe, hPf]; exact single_mul_single_of_ne (h := hne) ..
  have hfe : Pf * Pe = 0 := by rw [hPe, hPf]; exact single_mul_single_of_ne (h := Ne.symm hne) ..
  have hsub : bad k - rho0 k = ((δ k : ℝ) : ℂ) • (Pe - Pf) := by
    simp [bad, hPe, hPf]
  set B : Op (Vf k) 2 := ((δ k : ℝ) : ℂ) • (Pe + Pf) with hB
  have hBpsd : B.PosSemidef := by
    refine Matrix.PosSemidef.smul ((single_psd k _).add (single_psd k _)) ?_
    exact Complex.zero_le_real.mpr (δ_pos k).le
  have hsq : (((δ k : ℝ) : ℂ) • (Pe - Pf))ᴴ * (((δ k : ℝ) : ℂ) • (Pe - Pf)) = B * B := by
    have hPeH : Peᴴ = Pe := by rw [hPe, conjTranspose_single, star_one]
    have hPfH : Pfᴴ = Pf := by rw [hPf, conjTranspose_single, star_one]
    rw [conjTranspose_smul, conjTranspose_sub, hPeH, hPfH, hB]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.add_mul, Matrix.mul_add, hee, hff, hef, hfe]
    congr 1
    · simp [Complex.conj_ofReal]
  unfold WildeQIT.traceNorm
  rw [hsub, hsq, CFC.sqrt_mul_self B hBpsd.nonneg, hB]
  simp [Matrix.trace_smul, Matrix.trace_add, hPe, hPf, Matrix.trace_single_eq_same]
  ring


/-! ## The noise class, decoder, recovery -/

/-- Channel of a valid Kraus decomposition. -/
noncomputable def ofKD {W : Type} [Fintype W] [DecidableEq W] {d : ℕ} [NeZero d] (D : KDecomp W d)
    (hD : D.IsValid) : WildeQIT.QChannel (Cfg W d) (Cfg W d) where
  ι := Σ i, D.κ i
  K := fun p => ((Real.sqrt (D.pr p.1) : ℝ) : ℂ) • D.K p.1 p.2
  complete := by
    show ∑ p : (Σ i, D.κ i), (((Real.sqrt (D.pr p.1) : ℝ) : ℂ) • D.K p.1 p.2)ᴴ *
      (((Real.sqrt (D.pr p.1) : ℝ) : ℂ) • D.K p.1 p.2) = 1
    have h : ∀ p : (Σ i, D.κ i), (((Real.sqrt (D.pr p.1) : ℝ) : ℂ) • D.K p.1 p.2)ᴴ *
        (((Real.sqrt (D.pr p.1) : ℝ) : ℂ) • D.K p.1 p.2) = ((D.pr p.1 : ℝ) : ℂ) • ((D.K p.1 p.2)ᴴ * D.K p.1 p.2) := by
      intro p
      rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hD.1 p.1)]
    simp only [h]
    rw [Fintype.sum_sigma]
    simp only [← Finset.smul_sum, hD.2.2]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hD.2.1]
    simp

theorem ofKD_apply {W : Type} [Fintype W] [DecidableEq W] {d : ℕ} [NeZero d] (D : KDecomp W d)
    (hD : D.IsValid) (X : Op W d) : (ofKD D hD).apply X = D.apply X := by
  show ∑ p : (Σ i, D.κ i), (((Real.sqrt (D.pr p.1) : ℝ) : ℂ) • D.K p.1 p.2) * X *
      (((Real.sqrt (D.pr p.1) : ℝ) : ℂ) • D.K p.1 p.2)ᴴ = _
  rw [Fintype.sum_sigma]
  simp only [KDecomp.apply, KDecomp.chan, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hD.1 i)]

/-- The noise class: all channels, at every strength. -/
def nc : ℝ → ∀ k, Set (SupOp (Cfg (Vf k) 2) (Cfg (Vf k) 2)) := fun _ _ => {N | IsChannel N}

theorem nc_param : IsParametrizedClass (V := Vf) (d := 2) nc := by
  refine ⟨fun _ _ _ h => h, fun _ _ _ _ _ _ => subset_rfl, ?_, ?_⟩
  · intro τ _ _
    refine ⟨1, one_pos, fun k N hN => ?_⟩
    obtain ⟨D, ⟨hv, hap⟩, -⟩ := hN
    exact ⟨ofKD D hv, fun X => (ofKD_apply D hv X).trans (hap X)⟩
  · intro _ _ _ _ _ k N₁ h₁ N₂ h₂
    exact isChannel_comp h₁ h₂

/-- The decoding map: the trace. -/
noncomputable def dec (k : ℕ) : SupOp (Cfg (Vf k) 2) Unit := (trQ).apply

theorem dec_isDecoding : IsDecoding (V := Vf) (d := 2) dec := fun _ => ⟨trQ, fun _ => rfl⟩

/-- The family of singleton sets `{ρ₀}`. -/
def S0 : ∀ k, Set (Op (Vf k) 2) := fun k => {rho0 k}

theorem S0_convex : IsConvexStates (V := Vf) (d := 2) S0 := fun k =>
  ⟨convex_singleton _, fun ρ hρ => by rw [Set.mem_singleton_iff.mp hρ]; exact isState_rho0 k⟩

/-- The recovery channel `X ↦ Tr(X) ρ₀`. -/
noncomputable def rec (k : ℕ) : SupOp (Cfg (Vf k) 2) (Cfg (Vf k) 2) := (repQ (e0 k)).apply

theorem rec_of_trace (k : ℕ) {X : Op (Vf k) 2} (hX : X.trace = 1) : rec k X = rho0 k := by
  rw [rec, repQ_apply, hX, one_smul]; rfl

theorem trDist_self {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    trDist X X = 0 := by
  rw [trDist, sub_self, tn_zero]

theorem rpow_pos' (k : ℕ) (c : ℝ) : 0 < ((famSize Vf k : ℝ) + 1) ^ (-c) := by
  apply Real.rpow_pos_of_pos; positivity

theorem rec_isRecovery : IsRecovery (V := Vf) (d := 2) S0 dec rec := by
  refine ⟨fun k => ⟨repQ (e0 k), fun _ => rfl⟩, fun k ρ hρ => ?_, ?_⟩
  · rw [rec_of_trace k hρ.2]; exact Set.mem_singleton _
  · refine ⟨1, 1, one_pos, one_pos, fun k ρ hρ => ?_⟩
    rw [Set.mem_singleton_iff.mp hρ]
    show trDist (dec k (rec k (rho0 k))) (dec k (rho0 k)) ≤ _
    rw [rec_of_trace k (rho0_trace k), trDist_self]
    have := rpow_pos' k 1
    linarith

theorem recoverable_of_channel (Nt : ∀ k, SupOp (Cfg (Vf k) 2) (Cfg (Vf k) 2))
    (hNt : ∀ k, IsChannel (Nt k)) : IsRecoverable (V := Vf) (d := 2) S0 dec rec Nt := by
  refine ⟨1, 1, one_pos, one_pos, fun k ρ hρ => ?_⟩
  rw [Set.mem_singleton_iff.mp hρ]
  have htr : (Nt k (rho0 k)).trace = 1 := by rw [isChannel_trace (hNt k), rho0_trace]
  show trDist (dec k (rho0 k)) (dec k (rec k (Nt k (rho0 k)))) ≤ _
  rw [rec_of_trace k htr, trDist_self]
  have := rpow_pos' k 1
  linarith


/-! ## The hypotheses of Lemma 1 hold -/

theorem famSize_Vf (k : ℕ) : ((famSize Vf k : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by
  simp [famSize]; ring

theorem hm1 : MapsTo (V := Vf) (d := 2) (fun k => (circ k (g1 k)).apply) S0 S0 := by
  refine ⟨2, 1, two_pos, one_pos, fun k ρ _ => ⟨rho0 k, Set.mem_singleton _, ?_⟩⟩
  show trDist ((circ k (g1 k)).apply ρ) (rho0 k) ≤ _
  rw [circ_apply, trDist]
  simp only [g1]
  rw [tn_bad_sub, famSize_Vf, Real.rpow_neg_one, δ]
  have : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  rw [div_eq_mul_inv, one_mul]

theorem hm2 : MapsTo (V := Vf) (d := 2) (fun k => (circ k (g2 k)).apply) S0 S0 := by
  refine ⟨1, 1, one_pos, one_pos, fun k ρ hρ => ⟨rho0 k, Set.mem_singleton _, ?_⟩⟩
  rw [Set.mem_singleton_iff.mp hρ]
  show trDist ((circ k (g2 k)).apply (rho0 k)) (rho0 k) ≤ _
  rw [circ_apply, g2_rho0, trDist_self]
  have := rpow_pos' k 1
  linarith

theorem hcrit0 : IsCritData 1 1 (fun _ _ => (0 : ℝ)) :=
  ⟨one_pos, one_pos, continuousOn_const, rfl, fun _ _ _ _ _ _ => le_rfl⟩

theorem hFT1 : IsFTWith (V := Vf) (d := 2) (fun k => circ k (g1 k)) S0 S0 dec nc 1 1
    (fun _ _ => 0) := by
  intro τ ζ _ _ _ _
  refine ⟨rec, rec_isRecovery, fun N hN => ?_⟩
  have hch : ∀ k, IsChannel ((N k (0 : Fin 1)).1 (1 : Fin 2)) := fun k => (hN k (0 : Fin 1)).1 1
  refine ⟨fun k => (N k (0 : Fin 1)).1 (1 : Fin 2), fun k => hch k, ?_,
    recoverable_of_channel _ hch⟩
  refine ⟨1, 1, one_pos, one_pos, fun k ρ hρ => ?_⟩
  show trDist ((circ k (g1 k)).noisy (N k) ρ)
    ((N k (0 : Fin 1)).1 (1 : Fin 2) ((circ k (g1 k)).apply ρ)) ≤ _
  rw [circ_noisy, circ_apply]
  simp only [g1]
  rw [trDist_self]
  have := rpow_pos' k 1
  linarith

theorem hFT2 : IsFTWith (V := Vf) (d := 2) (fun k => circ k (g2 k)) S0 S0 dec nc 1 1
    (fun _ _ => 0) := by
  intro τ ζ _ _ _ _
  refine ⟨rec, rec_isRecovery, fun N hN => ?_⟩
  have hch1 : ∀ k, IsChannel ((N k (0 : Fin 1)).1 (1 : Fin 2)) :=
    fun k => (hN k (0 : Fin 1)).1 1
  have hch0 : ∀ k, IsChannel ((N k (0 : Fin 1)).1 (0 : Fin 2)) :=
    fun k => (hN k (0 : Fin 1)).1 0
  have hch : ∀ k, IsChannel ((N k (0 : Fin 1)).1 (1 : Fin 2) ∘ (N k (0 : Fin 1)).1 (0 : Fin 2)) :=
    fun k => isChannel_comp (hch1 k) (hch0 k)
  refine ⟨fun k => (N k (0 : Fin 1)).1 (1 : Fin 2) ∘ (N k (0 : Fin 1)).1 (0 : Fin 2),
    fun k => hch k, ?_, recoverable_of_channel _ hch⟩
  refine ⟨1, 1, one_pos, one_pos, fun k ρ hρ => ?_⟩
  rw [Set.mem_singleton_iff.mp hρ]
  show trDist ((circ k (g2 k)).noisy (N k) (rho0 k))
    (((N k (0 : Fin 1)).1 (1 : Fin 2) ∘ (N k (0 : Fin 1)).1 (0 : Fin 2))
      ((circ k (g2 k)).apply (rho0 k))) ≤ _
  rw [circ_noisy, circ_apply, g2_rho0,
    g2_of_psd k (isChannel_psd (hch0 k) (rho0_psd k)), Function.comp_apply, trDist_self]
  have := rpow_pos' k 1
  linarith

theorem hne2 : ∀ᶠ k in Filter.atTop, 0 < (circ k (g2 k)).b :=
  Filter.Eventually.of_forall fun _ => Nat.one_pos

/-! ## The conclusion fails -/

theorem nstar_noiseIn (k : ℕ) (τ : ℝ) :
    ((circ k (g2 k)).comp (circ k (g1 k))).NoiseIn (nc τ k) 0 (nstar k) := by
  intro a
  refine ⟨fun i => ?_, ?_⟩
  · show IsChannel (if (a : ℕ) = 0 ∧ (i : ℕ) = 1 then (repQ (e0 k)).apply else id)
    split_ifs
    · exact ⟨repQ (e0 k), fun _ => rfl⟩
    · exact isChannel_id
  · fin_cases a <;> exact trivial

theorem conclusion_fails (τs' ζs' : ℝ) (η : ℝ → ℝ → ℝ) (hc : IsCritData τs' ζs' η) :
    ¬ IsFTWith (V := Vf) (d := 2) (fun k => (circ k (g2 k)).comp (circ k (g1 k))) S0 S0 dec nc
      τs' ζs' η := by
  intro hFT
  obtain ⟨R, -, hR⟩ := hFT (τs' / 2) 0 (by linarith [hc.1]) (by linarith [hc.1]) le_rfl hc.2.1
  obtain ⟨Nt, hNt, ⟨C, c, hC, hc', hb⟩, -⟩ := hR nstar (fun k => nstar_noiseIn k (τs' / 2))
  have key : ∀ k : ℕ, (1 : ℝ) ≤ C * ((k : ℝ) + 2) ^ (-c) := by
    intro k
    have h := hb k (rho0 k) (Set.mem_singleton _)
    simp only at h
    rw [comp_noisy, comp_apply] at h
    simp only [g1] at h
    rw [rep_bad, g2_rho0, g2_bad, isChannel_zero (hNt k), trDist, sub_zero, tn_rho0,
      famSize_Vf] at h
    exact h
  -- choose `k` large
  set M : ℝ := C ^ c⁻¹ with hM
  obtain ⟨k, hk⟩ := exists_nat_gt M
  have hk2 : M < (k : ℝ) + 2 := by linarith
  have hMnn : 0 ≤ M := Real.rpow_nonneg hC.le _
  have hpow : C < ((k : ℝ) + 2) ^ c := by
    have h1 : M ^ c < ((k : ℝ) + 2) ^ c := Real.rpow_lt_rpow hMnn hk2 hc'
    rwa [hM, Real.rpow_inv_rpow hC.le hc'.ne'] at h1
  have hpos : 0 < ((k : ℝ) + 2) ^ c := Real.rpow_pos_of_pos (by positivity) _
  have := key k
  rw [Real.rpow_neg (by positivity)] at this
  rw [← div_eq_mul_inv, le_div_iff₀ hpos, one_mul] at this
  linarith

end L1Dis

open L1Dis in
/-- **Lemma 1 is false as formalized.** The circuit gates are arbitrary maps `SupOp`, not
channels; a non-linear gate breaks the composition. -/
theorem solution : ¬ (∀ {V : ℕ → Type} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)] {d : ℕ}
    [NeZero d] {Lg : Type} [Fintype Lg] [DecidableEq Lg]
    (S₁ S₂ S₃ : ∀ k, Set (Op (V k) d)) (_hS₁ : IsConvexStates S₁) (_hS₂ : IsConvexStates S₂)
    (_hS₃ : IsConvexStates S₃) (D₂ D₃ : ∀ k, SupOp (Cfg (V k) d) Lg) (_hD₂ : IsDecoding D₂)
    (_hD₃ : IsDecoding D₃) (𝒩 : ℝ → ∀ k, Set (SupOp (Cfg (V k) d) (Cfg (V k) d)))
    (_h𝒩 : IsParametrizedClass 𝒩) (Λ₁ Λ₂ : ∀ k, QLCircuit (V k) d)
    (_hm₁ : MapsTo (fun k => (Λ₁ k).apply) S₁ S₂) (_hm₂ : MapsTo (fun k => (Λ₂ k).apply) S₂ S₃)
    (τs ζs : ℝ) (η₁ η₂ : ℝ → ℝ → ℝ) (_hc₁ : IsCritData τs ζs η₁) (_hc₂ : IsCritData τs ζs η₂)
    (_hFT₁ : IsFTWith Λ₁ S₁ S₂ D₂ 𝒩 τs ζs η₁) (_hFT₂ : IsFTWith Λ₂ S₂ S₃ D₃ 𝒩 τs ζs η₂)
    (_hne₂ : ∀ᶠ k in Filter.atTop, 0 < (Λ₂ k).b),
    ∃ (τs' ζs' : ℝ) (η : ℝ → ℝ → ℝ), IsCritData τs' ζs' η ∧ ζs' ≤ ζs ∧
      (∀ τ ζ : ℝ, 0 < τ → τ < τs' → 0 ≤ ζ → ζ < ζs' → τ + η₁ τ ζ < τs) ∧
      IsFTWith (fun k => (Λ₂ k).comp (Λ₁ k)) S₁ S₃ D₃ 𝒩 τs' ζs' η) := by
  intro h
  obtain ⟨τs', ζs', η, hc, -, -, hFT⟩ :=
    h (V := Vf) (d := 2) (Lg := Unit) S0 S0 S0 S0_convex S0_convex S0_convex dec dec
      dec_isDecoding dec_isDecoding nc nc_param (fun k => circ k (g1 k)) (fun k => circ k (g2 k))
      hm1 hm2 1 1 (fun _ _ => 0) (fun _ _ => 0) hcrit0 hcrit0 hFT1 hFT2 hne2
  exact conclusion_fails τs' ζs' η hc hFT
