-- Prove2me | solution 1 for QAdvOpNorm.theorem_3_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:47:51.312256+00:00
-- url     : https://prove2.me/submissions/18f4c6df-025e-42d5-acc3-fd6f10ddbda1

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
import Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle
import Definitions.hex_24.hex_87.Def_QAdvOpNorm_Game
import Theorems.hex_34.hex_d2.Thm_QAdvOpNorm_fact_2_2
import Theorems.hex_6b.hex_9c.Thm_QAdvOpNorm_fact_2_4
import Theorems.hex_7d.hex_fa.Thm_QAdvOpNorm_theorem_3_3

set_option autoImplicit false

open Matrix WithLp
open scoped ComplexOrder

open QAdvOpNorm

namespace CX

/-- slice-wise membership in `L_P ⊗ H_Z` -/
def InL (Ω : BaseModel) (P : ℕ) {Z : Type} (v : Ω.space.F × Z → ℂ) : Prop :=
  ∀ z, (toLp 2 fun H => v (H, z)) ∈ Ω.L P

lemma projMat_mulVec {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℂ (EuclideanSpace ℂ ι)) (w : ι → ℂ) :
    projMat K *ᵥ w = ofLp (K.starProjection (toLp 2 w)) := by
  have h := ofLp_toEuclideanCLM (𝕜 := ℂ) (projMat K) (toLp 2 w)
  rw [ofLp_toLp] at h
  rw [← h]
  simp [projMat]

lemma tensorId_mulVec_apply {ι Z : Type} [Fintype ι] [Fintype Z] [DecidableEq Z]
    (X : Matrix ι ι ℂ) (v : ι × Z → ℂ) (p : ι × Z) :
    (tensorId Z X *ᵥ v) p = (X *ᵥ fun i => v (i, p.2)) p.1 := by
  simp only [tensorId, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma inL_iff (Ω : BaseModel) (P : ℕ) {Z : Type} [Fintype Z] [DecidableEq Z]
    (v : Ω.space.F × Z → ℂ) :
    tensorId Z (Ω.projLe P) *ᵥ v = v ↔ InL Ω P v := by
  constructor
  · intro h z
    have hz : Ω.projLe P *ᵥ (fun H => v (H, z)) = fun H => v (H, z) := by
      funext H
      have := congrFun h (H, z)
      rw [tensorId_mulVec_apply] at this
      exact this
    rw [BaseModel.projLe, projMat_mulVec] at hz
    rw [← Submodule.starProjection_eq_self_iff]
    apply_fun toLp 2 at hz
    simpa using hz
  · intro h
    funext p
    rw [tensorId_mulVec_apply, BaseModel.projLe, projMat_mulVec,
      Submodule.starProjection_eq_self_iff.mpr (h p.2)]

lemma L_mono (Ω : BaseModel) {P Q : ℕ} (h : P ≤ Q) : Ω.L P ≤ Ω.L Q := by
  cases Ω with
  | qrom N M hN hM =>
    show funL N M P ≤ funL N M Q
    apply Submodule.span_mono
    rintro _ ⟨D, rfl⟩
    exact ⟨⟨D.1, le_trans D.2 h⟩, rfl⟩
  | qrpm N hN =>
    show permL N P ≤ permL N Q
    apply Submodule.span_mono
    rintro _ ⟨α, rfl⟩
    exact ⟨⟨α.1, α.2.1, le_trans α.2.2 h⟩, rfl⟩

lemma InL.mono {Ω : BaseModel} {P Q : ℕ} {Z : Type} {v : Ω.space.F × Z → ℂ}
    (hv : InL Ω P v) (h : P ≤ Q) : InL Ω Q v := fun z => L_mono Ω h (hv z)

/-- action of an oracle-controlled family `Σ_H |H⟩⟨H| ⊗ X^H` -/
def act {F Z1 Z2 : Type} [Fintype Z2] (X : F → Matrix Z1 Z2 ℂ) (v : F × Z2 → ℂ) :
    F × Z1 → ℂ :=
  fun p => ∑ z, X p.1 p.2 z * v (p.1, z)

/-- the family raises the database size by at most `k` -/
def Raise (Ω : BaseModel) (k : ℕ) {Z1 Z2 : Type} [Fintype Z2]
    (X : Ω.space.F → Matrix Z1 Z2 ℂ) : Prop :=
  ∀ P (v : Ω.space.F × Z2 → ℂ), InL Ω P v → InL Ω (P + k) (act X v)

lemma Raise.mono {Ω : BaseModel} {k k' : ℕ} {Z1 Z2 : Type} [Fintype Z2]
    {X : Ω.space.F → Matrix Z1 Z2 ℂ} (hX : Raise Ω k X) (h : k ≤ k') : Raise Ω k' X :=
  fun P v hv => (hX P v hv).mono (by omega)

lemma act_mul {F Z1 Z2 Z3 : Type} [Fintype Z2] [Fintype Z3]
    (X : F → Matrix Z1 Z2 ℂ) (Y : F → Matrix Z2 Z3 ℂ) (v : F × Z3 → ℂ) :
    act (fun H => X H * Y H) v = act X (act Y v) := by
  funext p
  simp only [act, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro z _; apply Finset.sum_congr rfl; intro y _; ring

lemma Raise.mul {Ω : BaseModel} {a b : ℕ} {Z1 Z2 Z3 : Type} [Fintype Z2] [Fintype Z3]
    {X : Ω.space.F → Matrix Z1 Z2 ℂ} {Y : Ω.space.F → Matrix Z2 Z3 ℂ}
    (hX : Raise Ω a X) (hY : Raise Ω b Y) : Raise Ω (a + b) (fun H => X H * Y H) := by
  intro P v hv
  rw [act_mul]
  have := hX _ _ (hY P v hv)
  rwa [show P + b + a = P + (a + b) by omega] at this

lemma toLp_sum_smul {F Z : Type} [Fintype F] [Fintype Z] (c : Z → ℂ) (f : Z → F → ℂ) :
    (toLp 2 (fun H => ∑ z, c z * f z H) : EuclideanSpace ℂ F) =
      ∑ z, c z • (toLp 2 (f z) : EuclideanSpace ℂ F) := by
  ext H
  simp [Finset.sum_apply]

lemma inL_sum_smul {Ω : BaseModel} {P : ℕ} {Z1 Z2 : Type} [Fintype Z2]
    (c : Z1 → Z2 → ℂ) (v : Ω.space.F × Z2 → ℂ) (hv : InL Ω P v) :
    InL Ω P (fun p : Ω.space.F × Z1 => ∑ z, c p.2 z * v (p.1, z)) := by
  intro z1
  rw [toLp_sum_smul (fun z => c z1 z) (fun z H => v (H, z))]
  exact Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (hv z)

lemma inL_lin {Ω : BaseModel} {P : ℕ} {Z : Type} (c d : ℂ) (v w : Ω.space.F × Z → ℂ)
    (hv : InL Ω P v) (hw : InL Ω P w) : InL Ω P (fun p => c * v p + d * w p) := by
  intro z
  have : (toLp 2 fun H => c * v (H, z) + d * w (H, z) : EuclideanSpace ℂ Ω.space.F) =
      c • (toLp 2 fun H => v (H, z)) + d • (toLp 2 fun H => w (H, z)) := by
    ext H; simp
  rw [this]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hv z)) (Submodule.smul_mem _ _ (hw z))

lemma Raise.const {Ω : BaseModel} {Z1 Z2 : Type} [Fintype Z2] (U : Matrix Z1 Z2 ℂ) :
    Raise Ω 0 (fun _ => U) := by
  intro P v hv
  exact inL_sum_smul (fun z1 z2 => U z1 z2) v hv

lemma act_phaseOp {Ω : OracleSpace} {Z : Type} [Fintype Z] [DecidableEq Z]
    (q : Z → Ω.X × Fin Ω.m) (v : Ω.F × Z → ℂ) :
    act (fun H => Ω.phaseOp q H) v = Ω.purPhaseOp q *ᵥ v := by
  funext p
  rw [OracleSpace.purPhaseOp, mulVec_diagonal]
  simp [act, OracleSpace.phaseOp, diagonal_apply]

lemma Raise.phase (Ω : BaseModel) {Z : Type} [Fintype Z] [DecidableEq Z]
    (q : Z → Ω.space.X × Fin Ω.space.m) : Raise Ω 1 (fun H => Ω.space.phaseOp q H) := by
  intro P v hv
  rw [act_phaseOp]
  rw [← inL_iff] at hv ⊢
  cases Ω with
  | qrom N M hN hM => exact fact_2_2 N M hN hM Z q P v hv
  | qrpm N hN => exact fact_2_4 N hN Z q P v hv

lemma omega_star (m k k' : ℕ) (h : m ∣ k + k') : star (omega m k) = omega m k' := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [omega]
  obtain ⟨c, hc⟩ := h
  have hk' : (k' : ℂ) = m * c - k := by
    have : ((k + k' : ℕ) : ℂ) = ((m * c : ℕ) : ℂ) := by rw [hc]
    push_cast at this; linear_combination this
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold omega
  change (starRingEnd ℂ) _ = _
  rw [← Complex.exp_conj, hk']
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (↑m * ↑c - ↑k) / ↑m =
      (c : ℂ) * (2 * Real.pi * Complex.I) + (-(2 * Real.pi * Complex.I * k / m)) by
    field_simp; ring]
  rw [Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
  ring

lemma phase_star (Ω : OracleSpace) (H : Ω.F) (x : Ω.X) (u : Fin Ω.m) :
    star (Ω.phase H (x, u)) = Ω.phase H (x, -u) := by
  unfold OracleSpace.phase
  apply omega_star
  have h2 : Ω.m ∣ (-u : Fin Ω.m).val + u.val := by
    rw [Fin.val_neg' u]
    have hu := u.2
    rcases Nat.eq_zero_or_pos u.val with h0 | hpos
    · rw [h0, Nat.sub_zero, Nat.mod_self]; simp
    · rw [Nat.mod_eq_of_lt (by omega)]
      exact ⟨1, by omega⟩
  simp only
  rw [← add_mul, add_comm]
  exact Dvd.dvd.mul_right h2 _

lemma phaseOp_conjTranspose {Ω : OracleSpace} {Z : Type} [DecidableEq Z]
    (q : Z → Ω.X × Fin Ω.m) (H : Ω.F) :
    (Ω.phaseOp q H)ᴴ = Ω.phaseOp (fun z => ((q z).1, -(q z).2)) H := by
  unfold OracleSpace.phaseOp
  rw [diagonal_conjTranspose]
  congr 1
  funext z
  simp only [Pi.star_apply]
  rw [show q z = ((q z).1, (q z).2) from rfl, phase_star]

lemma Raise.phase_adj (Ω : BaseModel) {Z : Type} [Fintype Z] [DecidableEq Z]
    (q : Z → Ω.space.X × Fin Ω.space.m) :
    Raise Ω 1 (fun H => (Ω.space.phaseOp q H)ᴴ) := by
  have : (fun H => (Ω.space.phaseOp q H)ᴴ) =
      fun H => Ω.space.phaseOp (fun z => ((q z).1, -(q z).2)) H := by
    funext H; exact phaseOp_conjTranspose q H
  rw [this]
  exact Raise.phase Ω _

/-- the family and its adjoint family both raise the size by at most `k` -/
def Good (Ω : BaseModel) (k : ℕ) {Z1 Z2 : Type} [Fintype Z1] [Fintype Z2]
    (X : Ω.space.F → Matrix Z1 Z2 ℂ) : Prop :=
  Raise Ω k X ∧ Raise Ω k (fun H => (X H)ᴴ)

lemma Good.mono {Ω : BaseModel} {k k' : ℕ} {Z1 Z2 : Type} [Fintype Z1] [Fintype Z2]
    {X : Ω.space.F → Matrix Z1 Z2 ℂ} (hX : Good Ω k X) (h : k ≤ k') : Good Ω k' X :=
  ⟨hX.1.mono h, hX.2.mono h⟩

lemma Good.mul {Ω : BaseModel} {a b : ℕ} {Z1 Z2 Z3 : Type} [Fintype Z1] [Fintype Z2]
    [Fintype Z3] {X : Ω.space.F → Matrix Z1 Z2 ℂ} {Y : Ω.space.F → Matrix Z2 Z3 ℂ}
    (hX : Good Ω a X) (hY : Good Ω b Y) : Good Ω (a + b) (fun H => X H * Y H) := by
  refine ⟨hX.1.mul hY.1, ?_⟩
  have := hY.2.mul hX.2
  simp only [conjTranspose_mul]
  exact this.mono (by omega)

lemma Good.adj {Ω : BaseModel} {k : ℕ} {Z1 Z2 : Type} [Fintype Z1] [Fintype Z2]
    {X : Ω.space.F → Matrix Z1 Z2 ℂ} (hX : Good Ω k X) : Good Ω k (fun H => (X H)ᴴ) := by
  refine ⟨hX.2, ?_⟩
  simp only [conjTranspose_conjTranspose]
  exact hX.1

lemma Good.const {Ω : BaseModel} {Z1 Z2 : Type} [Fintype Z1] [Fintype Z2]
    (U : Matrix Z1 Z2 ℂ) : Good Ω 0 (fun _ => U) := ⟨Raise.const U, Raise.const Uᴴ⟩

lemma Good.phase (Ω : BaseModel) {Z : Type} [Fintype Z] [DecidableEq Z]
    (q : Z → Ω.space.X × Fin Ω.space.m) : Good Ω 1 (fun H => Ω.space.phaseOp q H) :=
  ⟨Raise.phase Ω q, Raise.phase_adj Ω q⟩

lemma good_runTo (Ω : BaseModel) {Z : Type} [Fintype Z] [DecidableEq Z] {t : ℕ}
    (c : QCirc Ω.space Z t) (k : ℕ) : Good Ω k (fun H => c.runTo H k) := by
  induction k with
  | zero => exact Good.const (c.U 0)
  | succ k ih =>
    have := ((Good.const (Ω := Ω) (c.U (k+1))).mul (Good.phase Ω (c.q k))).mul ih
    exact this.mono (by omega)

section Lifts

variable {Ω : BaseModel} (G : Game Ω.space) {T : ℕ} {A : Type} [Fintype A] [DecidableEq A]
  (alg : OnlineAlg G.Pub T A)

/-- block-diagonal operator in the `A ⊗ W` registers -/
def blk (B : A × alg.W → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ) :
    Matrix (Full G alg) (Full G alg) ℂ :=
  fun r c => if r.1 = c.1 ∧ r.2.1 = c.2.1 then B (r.1, r.2.1) r.2.2 c.2.2 else 0

omit [Fintype A] in
lemma blk_conjTranspose (B : A × alg.W → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ) :
    (blk G alg B)ᴴ = blk G alg (fun aw => (B aw)ᴴ) := by
  ext ⟨a, w, x⟩ ⟨a', w', x'⟩
  simp only [conjTranspose_apply, blk]
  by_cases h : a = a' ∧ w = w'
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), star_zero]

lemma act_blk (B : Ω.space.F → A × alg.W → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ)
    (v : Ω.space.F × Full G alg → ℂ) (H : Ω.space.F) (a : A) (w : alg.W) (cp : G.C × G.Pub) :
    act (fun H => blk G alg (B H)) v (H, (a, w, cp)) =
      act (fun H => B H (a, w)) (fun q : Ω.space.F × (G.C × G.Pub) => v (q.1, (a, w, q.2)))
        (H, cp) := by
  show ∑ z : A × (alg.W × (G.C × G.Pub)), blk G alg (B H) (a, w, cp) z * v (H, z) =
    ∑ z, B H (a, w) cp z * v (H, (a, w, z))
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single w]
    · simp [blk]
    · intro w' _ hw
      apply Finset.sum_eq_zero
      intro y _
      simp [blk, Ne.symm hw]
    · simp
  · intro a' _ ha
    apply Finset.sum_eq_zero
    intro y _
    simp [blk, Ne.symm ha]
  · simp

lemma raise_blk {k : ℕ} (B : Ω.space.F → A × alg.W → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ)
    (hB : ∀ aw, Raise Ω k (fun H => B H aw)) : Raise Ω k (fun H => blk G alg (B H)) := by
  intro P v hv z
  obtain ⟨a, w, cp⟩ := z
  have hsub : InL Ω P (fun q : Ω.space.F × (G.C × G.Pub) => v (q.1, (a, w, q.2))) :=
    fun cp => hv (a, w, cp)
  have := hB (a, w) P _ hsub cp
  simpa only [act_blk] using this

lemma good_blk {k : ℕ} (B : Ω.space.F → A × alg.W → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ)
    (hB : ∀ aw, Good Ω k (fun H => B H aw)) : Good Ω k (fun H => blk G alg (B H)) := by
  refine ⟨raise_blk G alg B (fun aw => (hB aw).1), ?_⟩
  simp only [blk_conjTranspose]
  exact raise_blk G alg (fun H aw => (B H aw)ᴴ) (fun aw => (hB aw).2)

omit [Fintype A] in
lemma liftG_eq_blk (X : Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ) :
    liftG G alg X = blk G alg (fun _ => X) := rfl

omit [Fintype A] in
lemma liftCtrl_eq_blk (X : Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ) (b : A × alg.W → Bool) :
    liftCtrl G alg X b = blk G alg (fun aw => if b aw then X else 1) := by
  ext r c
  simp only [liftCtrl, blk]
  by_cases h : r.1 = c.1 ∧ r.2.1 = c.2.1
  · rw [if_pos h, if_pos h]
    by_cases hb : b (r.1, r.2.1) = true
    · simp [hb]
    · simp [hb, one_apply]
  · rw [if_neg h, if_neg h]

lemma good_liftG {k : ℕ} {X : Ω.space.F → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ}
    (hX : Good Ω k X) : Good Ω k (fun H => QAdvOpNorm.liftG G alg (X H)) :=
  good_blk G alg (fun H _ => X H) (fun _ => hX)

lemma good_liftCtrl {k : ℕ} {X : Ω.space.F → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ}
    (hX : Good Ω k X) (b : A × alg.W → Bool) :
    Good Ω k (fun H => QAdvOpNorm.liftCtrl G alg (X H) b) := by
  simp only [liftCtrl_eq_blk]
  refine good_blk G alg (fun H aw => if b aw then X H else 1) (fun aw => ?_)
  by_cases hb : b aw = true
  · simp only [hb, if_true]; exact hX
  · simp only [hb]; exact (Good.const (Ω := Ω) (1 : Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ)).mono
      (Nat.zero_le _)

lemma good_advRunTo (k : ℕ) : Good Ω k (fun H => QAdvOpNorm.advRunTo G alg H k) := by
  induction k with
  | zero => exact Good.const _
  | succ k ih =>
    have h1 : Good Ω 1 (fun H => QAdvOpNorm.liftCtrl G alg (G.iface.run H) (alg.ctrl k)) :=
      good_liftCtrl G alg (good_runTo Ω G.iface 1) (alg.ctrl k)
    have := ((Good.const (Ω := Ω) (liftA G alg (alg.U (k+1)))).mul h1).mul ih
    exact this.mono (by omega)

lemma good_jointU : Good Ω (G.TV + alg.t + G.TS) (fun H => QAdvOpNorm.jointU G alg H) := by
  have h1 : Good Ω G.TV (fun H => QAdvOpNorm.liftG G alg (G.verify.run H)) :=
    good_liftG G alg (good_runTo Ω G.verify G.TV)
  have h2 := good_advRunTo G alg alg.t
  have h3 : Good Ω G.TS (fun H => QAdvOpNorm.liftG G alg (G.sample.run H)) :=
    good_liftG G alg (good_runTo Ω G.sample G.TS)
  exact (h1.mul h2).mul h3

/-- the isometry `I_A ⊗ |0⟩_rest` -/
def Jmat : Matrix (Full G alg) A ℂ := fun r a => if r.1 = a then restInit G alg r.2 else 0

lemma pulled_general (Y : Matrix (Full G alg) (Full G alg) ℂ) (a a' : A) :
    ((Jmat G alg)ᴴ * Y * Jmat G alg) a a' =
      ∑ r, ∑ r', star (restInit G alg r) * Y (a, r) (a', r') * restInit G alg r' := by
  have hJ : ∀ (y : Full G alg) (b : A),
      (Jmat G alg)ᴴ b y = if y.1 = b then star (restInit G alg y.2) else 0 := by
    intro y b
    simp only [conjTranspose_apply, Jmat]
    split_ifs <;> simp
  have hrow : ∀ x : Full G alg,
      ((Jmat G alg)ᴴ * Y) a x = ∑ r, star (restInit G alg r) * Y (a, r) x := by
    intro x
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · apply Finset.sum_congr rfl; intro r _; rw [hJ]; simp
    · intro b _ hb; apply Finset.sum_eq_zero; intro r _; rw [hJ]; simp [hb]
    · simp
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a']
  · simp only [hrow, Jmat, if_true, Finset.sum_mul]
    rw [Finset.sum_comm]
  · intro b _ hb; apply Finset.sum_eq_zero; intro r _; simp [Jmat, hb]
  · simp

lemma pulledOp_eq (H : Ω.space.F) (Pr : Matrix (Full G alg) (Full G alg) ℂ) :
    pulledOp G alg H Pr =
      (Jmat G alg)ᴴ * ((QAdvOpNorm.jointU G alg H)ᴴ * Pr * QAdvOpNorm.jointU G alg H) *
        Jmat G alg := by
  ext a a'
  rw [pulled_general]
  rfl

lemma raise_pulledOp (Pr : Matrix (Full G alg) (Full G alg) ℂ) :
    Raise Ω (2 * (G.TS + alg.t + G.TV)) (fun H => pulledOp G alg H Pr) := by
  have hJ := good_jointU G alg
  have h := (((Good.const (Ω := Ω) (Jmat G alg)ᴴ).mul ((hJ.adj.mul (Good.const Pr)).mul hJ)).mul
    (Good.const (Jmat G alg))).1
  have heq : (fun H => pulledOp G alg H Pr) = fun H => (Jmat G alg)ᴴ *
      ((QAdvOpNorm.jointU G alg H)ᴴ * Pr * QAdvOpNorm.jointU G alg H) * Jmat G alg := by
    funext H; exact pulledOp_eq G alg H Pr
  rw [heq]
  exact h.mono (by omega)

lemma raise_gameOp : Raise Ω (2 * (G.TS + alg.t + G.TV)) (fun H => gameOp G alg H) := by
  have h1 := raise_pulledOp G alg (accProj G alg)
  have h2 := raise_pulledOp G alg (rejProj G alg)
  intro P v hv
  have e1 := h1 P v hv
  have e2 := h2 P v hv
  unfold gameOp
  rcases hk : G.kind with _ | _
  · simpa only [hk] using e1
  · have heq : act (fun H => match GameKind.decision with
        | .search => pulledOp G alg H (accProj G alg)
        | .decision => (1 / 2 : ℂ) • (pulledOp G alg H (accProj G alg) -
            pulledOp G alg H (rejProj G alg))) v =
        fun p => (1 / 2 : ℂ) * act (fun H => pulledOp G alg H (accProj G alg)) v p +
          (-(1 / 2) : ℂ) * act (fun H => pulledOp G alg H (rejProj G alg)) v p := by
      funext p
      simp only [act, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro z _; ring
    rw [heq]
    exact inL_lin _ _ _ _ e1 e2

lemma purOp_mulVec (v : Ω.space.F × A → ℂ) :
    purOp G alg *ᵥ v = act (fun H => gameOp G alg H) v := by
  funext p
  simp only [mulVec, dotProduct, purOp, act, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro b _ hb; apply Finset.sum_eq_zero; intro a _; simp [Ne.symm hb]
  · simp

lemma purOp_InL (P : ℕ) (v : Ω.space.F × A → ℂ) (hv : InL Ω P v) :
    InL Ω (P + G.r T) (purOp G alg *ᵥ v) := by
  rw [purOp_mulVec]
  refine (raise_gameOp G alg P v hv).mono ?_
  have := alg.ht
  simp only [Game.r]; omega

/-- Lemma B.1, second part. -/
theorem purOp_raise (P : ℕ) (v : Ω.space.F × A → ℂ)
    (hv : tensorId A (Ω.projLe P) *ᵥ v = v) :
    tensorId A (Ω.projLe (P + G.r T)) *ᵥ (purOp G alg *ᵥ v) = purOp G alg *ᵥ v := by
  rw [inL_iff] at hv ⊢
  exact purOp_InL G alg P v hv

end Lifts

end CX
namespace CX

lemma normSq_eq_norm_sq {ι : Type} [Fintype ι] (v : ι → ℂ) :
    normSq v = ‖(toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [normSq, Complex.normSq_eq_norm_sq]

lemma normSq_nonneg' {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ normSq v := by
  rw [normSq_eq_norm_sq]; positivity

lemma norm_mulVec_le {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (v : ι → ℂ) :
    ‖(toLp 2 (X *ᵥ v) : EuclideanSpace ℂ ι)‖ ≤ opNorm X * ‖(toLp 2 v : EuclideanSpace ℂ ι)‖ := by
  have := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X).le_opNorm (toLp 2 v)
  simpa [opNorm] using this

lemma opNorm_nonneg' {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    0 ≤ opNorm X := norm_nonneg _

lemma opNorm_mul_le {ι : Type} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι ℂ) :
    opNorm (X * Y) ≤ opNorm X * opNorm Y := by
  unfold opNorm
  rw [map_mul]
  exact norm_mul_le _ _

lemma opNorm_le_of {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ v : ι → ℂ, normSq (X *ᵥ v) ≤ c ^ 2 * normSq v) : opNorm X ≤ c := by
  unfold opNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hc (fun x => ?_)
  have h1 := h (ofLp x)
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq, toLp_ofLp] at h1
  have h2 : ‖(toEuclideanCLM (n := ι) (𝕜 := ℂ) X) x‖ = ‖(toLp 2 (X *ᵥ ofLp x) : EuclideanSpace ℂ ι)‖ := by
    rw [← ofLp_toEuclideanCLM, toLp_ofLp]
  rw [h2]
  have h3 : (c * ‖x‖) ^ 2 = c ^ 2 * ‖x‖ ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp (by rw [h3]; exact h1)

lemma expect_norm_le {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (v : ι → ℂ) :
    ‖expect X v‖ ≤ opNorm X * normSq v := by
  have h1 : expect X v = inner ℂ (toLp 2 v : EuclideanSpace ℂ ι) (toLp 2 (X *ᵥ v)) := by
    rw [EuclideanSpace.inner_toLp_toLp, expect, dotProduct_comm]
  rw [h1, normSq_eq_norm_sq]
  calc ‖inner ℂ (toLp 2 v : EuclideanSpace ℂ ι) (toLp 2 (X *ᵥ v))‖
      ≤ ‖(toLp 2 v : EuclideanSpace ℂ ι)‖ * ‖(toLp 2 (X *ᵥ v) : EuclideanSpace ℂ ι)‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖(toLp 2 v : EuclideanSpace ℂ ι)‖ * (opNorm X * ‖(toLp 2 v : EuclideanSpace ℂ ι)‖) :=
        mul_le_mul_of_nonneg_left (norm_mulVec_le X v) (norm_nonneg _)
    _ = opNorm X * ‖(toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 := by ring

lemma conj_pow_trace {n : Type} [Fintype n] [DecidableEq n] (U D : Matrix n n ℂ)
    (hU : star U * U = 1) (m : ℕ) : (U * D * star U) ^ m = U * D ^ m * star U := by
  induction m with
  | zero =>
    simp only [pow_zero, mul_one]
    have : U ∈ unitaryGroup n ℂ := mem_unitaryGroup_iff'.mpr hU
    exact (mem_unitaryGroup_iff.mp this).symm
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    calc U * D ^ m * star U * (U * D * star U) = U * D ^ m * (star U * U) * D * star U := by
          simp only [mul_assoc]
      _ = U * (D ^ m * D) * star U := by rw [hU]; simp only [mul_one, mul_assoc]

/-- `|tr(ρE)|^{2k} ≤ tr(E^{2k})` for a density matrix `ρ` and a Hermitian `E`. -/
lemma trace_density_mul_pow_le {n : Type} [Fintype n] [DecidableEq n] (ρ E : Matrix n n ℂ)
    (hρ : IsDensity ρ) (hE : E.IsHermitian) (k : ℕ) :
    ‖trace (ρ * E)‖ ^ (2 * k) ≤ (trace (E ^ (2 * k))).re := by
  obtain ⟨hρpsd, hρtr⟩ := hρ
  set lam := hE.eigenvalues with hlam
  have hU : (hE.eigenvectorUnitary : Matrix n n ℂ) ∈ unitaryGroup n ℂ := hE.eigenvectorUnitary.2
  set U : Matrix n n ℂ := (hE.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  set D : Matrix n n ℂ := diagonal (RCLike.ofReal ∘ lam) with hD
  have hspec : E = U * D * star U := by
    have := hE.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hUU : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hUU' : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  set B := star U * ρ * U with hB
  have hBpsd : B.PosSemidef := by
    have := hρpsd.conjTranspose_mul_mul_same U
    simpa [B, star_eq_conjTranspose] using this
  have hq : ∀ i, 0 ≤ B i i := fun i => hBpsd.diag_nonneg
  have hq0 : ∀ i, 0 ≤ (B i i).re := fun i => by
    have := hq i; rw [Complex.le_def] at this; simpa using this.1
  have hqre : ∀ i, B i i = ((B i i).re : ℂ) := fun i => by
    have := hq i; rw [Complex.le_def] at this
    apply Complex.ext <;> simp [this.2.symm]
  have htrB : trace B = 1 := by
    rw [hB, Matrix.trace_mul_cycle, hUU', one_mul, hρtr]
  have hsum : ∑ i, (B i i).re = 1 := by
    have : (∑ i, B i i) = 1 := htrB
    have := congrArg Complex.re this
    simpa [Complex.re_sum] using this
  have hq1 : ∀ i, (B i i).re ≤ 1 := fun i => by
    rw [← hsum]; exact Finset.single_le_sum (fun j _ => hq0 j) (Finset.mem_univ i)
  have htr : trace (ρ * E) = ∑ i, B i i * (lam i : ℂ) := by
    have : trace (ρ * (U * D * star U)) = trace (B * D) := by
      rw [show ρ * (U * D * star U) = (ρ * U * D) * star U by simp only [mul_assoc]]
      rw [Matrix.trace_mul_comm]
      simp only [hB, mul_assoc]
    rw [hspec, this]
    simp [hD, Matrix.trace, Matrix.mul_diagonal]
  have htrE : trace (E ^ (2 * k)) = ∑ i, ((lam i : ℂ)) ^ (2 * k) := by
    rw [hspec, conj_pow_trace U D hUU, Matrix.trace_mul_cycle, hUU, one_mul, hD, diagonal_pow,
      trace_diagonal]
    simp
  have h1 : ‖trace (ρ * E)‖ ≤ ∑ i, (B i i).re * |lam i| := by
    rw [htr]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl; intro i _
    rw [hqre i, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (hq0 i)]
    simp
  have h2 : (∑ i, (B i i).re * |lam i|) ^ (2 * k) ≤ ∑ i, (B i i).re * |lam i| ^ (2 * k) :=
    Real.pow_arith_mean_le_arith_mean_pow Finset.univ _ _ (fun i _ => hq0 i) hsum
      (fun i _ => abs_nonneg _) _
  have h3 : ∑ i, (B i i).re * |lam i| ^ (2 * k) ≤ ∑ i, lam i ^ (2 * k) := by
    apply Finset.sum_le_sum; intro i _
    rw [pow_mul, sq_abs, ← pow_mul]
    calc (B i i).re * lam i ^ (2 * k) ≤ 1 * lam i ^ (2 * k) :=
          mul_le_mul_of_nonneg_right (hq1 i) ((even_two_mul k).pow_nonneg _)
      _ = _ := one_mul _
  have h4 : (trace (E ^ (2 * k))).re = ∑ i, lam i ^ (2 * k) := by
    rw [htrE, Complex.re_sum]
    apply Finset.sum_congr rfl; intro i _
    norm_cast
  calc ‖trace (ρ * E)‖ ^ (2 * k) ≤ (∑ i, (B i i).re * |lam i|) ^ (2 * k) :=
        pow_le_pow_left₀ (norm_nonneg _) h1 _
    _ ≤ _ := h2
    _ ≤ _ := h3
    _ = _ := h4.symm

end CX

namespace CX

lemma normSq_projMat_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℂ (EuclideanSpace ℂ ι)) (w : ι → ℂ) :
    normSq (projMat K *ᵥ w) ≤ normSq w := by
  rw [projMat_mulVec, normSq_eq_norm_sq, normSq_eq_norm_sq, toLp_ofLp]
  exact pow_le_pow_left₀ (norm_nonneg _) (K.norm_starProjection_apply_le (toLp 2 w)) 2

lemma normSq_prod {F Z : Type} [Fintype F] [Fintype Z] (v : F × Z → ℂ) :
    normSq v = ∑ z, normSq (fun H => v (H, z)) := by
  unfold normSq; rw [Fintype.sum_prod_type, Finset.sum_comm]

lemma normSq_prod' {F Z : Type} [Fintype F] [Fintype Z] (v : F × Z → ℂ) :
    normSq v = ∑ H, normSq (fun z => v (H, z)) := by
  unfold normSq; rw [Fintype.sum_prod_type]

lemma opNorm_tensorId_projLe_le (Ω : BaseModel) (P : ℕ) (A : Type) [Fintype A]
    [DecidableEq A] : opNorm (tensorId A (Ω.projLe P)) ≤ 1 := by
  apply opNorm_le_of _ 1 zero_le_one
  intro v
  rw [one_pow, one_mul, normSq_prod, normSq_prod]
  apply Finset.sum_le_sum; intro a _
  have : (fun H => (tensorId A (Ω.projLe P) *ᵥ v) (H, a)) =
      Ω.projLe P *ᵥ (fun H => v (H, a)) := by
    funext H; rw [tensorId_mulVec_apply]
  rw [this, BaseModel.projLe]
  exact normSq_projMat_le _ _

lemma projMat_isHermitian {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℂ (EuclideanSpace ℂ ι)) : (projMat K).IsHermitian := by
  have h := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm.map_star' K.starProjection
  rw [(isSelfAdjoint_starProjection K).star_eq] at h
  unfold projMat Matrix.IsHermitian
  rw [← star_eq_conjTranspose]
  exact h.symm

lemma tensorId_projLe_isHermitian (Ω : BaseModel) (P : ℕ) (A : Type) [DecidableEq A] :
    (tensorId A (Ω.projLe P)).IsHermitian := by
  unfold tensorId Matrix.IsHermitian
  rw [conjTranspose_kronecker, conjTranspose_one, BaseModel.projLe,
    (projMat_isHermitian (Ω.L P)).eq]

lemma expect_sandwich {ι : Type} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι ℂ)
    (hX : X.IsHermitian) (v : ι → ℂ) (hv : X *ᵥ v = v) : expect (X * Y * X) v = expect Y v := by
  unfold expect
  rw [← mulVec_mulVec, ← mulVec_mulVec, hv, dotProduct_mulVec]
  congr 1
  rw [← hX.eq, ← star_mulVec, hv]

section Moments

variable {Ω : BaseModel} (G : Game Ω.space) {T : ℕ} {A : Type} [Fintype A] [DecidableEq A]
  (alg : OnlineAlg G.Pub T A)

lemma opNorm_purOp_le (hG : G.WF) (halg : alg.WF) : opNorm (purOp G alg) ≤ 1 := by
  have h33 := (theorem_3_3 Ω.space G hG T A alg halg).1
  apply opNorm_le_of _ 1 zero_le_one
  intro v
  rw [one_pow, one_mul, normSq_prod', normSq_prod']
  apply Finset.sum_le_sum; intro H _
  have : (fun a => (purOp G alg *ᵥ v) (H, a)) = gameOp G alg H *ᵥ (fun a => v (H, a)) := by
    funext a; rw [purOp_mulVec]; rfl
  rw [this, normSq_eq_norm_sq, normSq_eq_norm_sq]
  have h1 := norm_mulVec_le (gameOp G alg H) (fun a => v (H, a))
  have h2 := (h33 H).2
  have h3 : ‖(toLp 2 (gameOp G alg H *ᵥ fun a => v (H, a)) : EuclideanSpace ℂ A)‖ ≤
      ‖(toLp 2 (fun a => v (H, a)) : EuclideanSpace ℂ A)‖ := by
    calc _ ≤ _ := h1
      _ ≤ 1 * ‖(toLp 2 (fun a => v (H, a)) : EuclideanSpace ℂ A)‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = _ := one_mul _
  exact pow_le_pow_left₀ (norm_nonneg _) h3 2

lemma sizeNorm_le_one (hG : G.WF) (halg : alg.WF) (P : ℕ) :
    sizeNorm (Ω.projLe P) (purOp G alg) ≤ 1 := by
  unfold sizeNorm
  have h1 := opNorm_tensorId_projLe_le Ω P A
  have h2 := opNorm_purOp_le G alg hG halg
  have h0 := opNorm_nonneg' (tensorId A (Ω.projLe P))
  have h0' := opNorm_nonneg' (purOp G alg)
  calc opNorm (tensorId A (Ω.projLe P) * purOp G alg * tensorId A (Ω.projLe P))
      ≤ opNorm (tensorId A (Ω.projLe P) * purOp G alg) * opNorm (tensorId A (Ω.projLe P)) :=
        opNorm_mul_le _ _
    _ ≤ (opNorm (tensorId A (Ω.projLe P)) * opNorm (purOp G alg)) *
          opNorm (tensorId A (Ω.projLe P)) :=
        mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) h0
    _ ≤ (1 * 1) * 1 := by
        apply mul_le_mul (mul_le_mul h1 h2 h0' zero_le_one) h1 h0 (by norm_num)
    _ = 1 := by ring

end Moments

lemma opSup_bdd (Ω : BaseModel) (G : Game Ω.space) (hG : G.WF) (P T : ℕ) :
    BddAbove {x | ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (alg : OnlineAlg G.Pub T A),
      alg.WF ∧ x = sizeNorm (Ω.projLe P) (purOp G alg)} := by
  refine ⟨1, ?_⟩
  rintro x ⟨A, _, _, alg, halg, rfl⟩
  exact sizeNorm_le_one G alg hG halg P

lemma le_opSup (Ω : BaseModel) (G : Game Ω.space) (hG : G.WF) (P T : ℕ) {A : Type} [Fintype A]
    [DecidableEq A] (alg : OnlineAlg G.Pub T A) (halg : alg.WF) :
    sizeNorm (Ω.projLe P) (purOp G alg) ≤ opSup Ω G P T :=
  le_csSup (opSup_bdd Ω G hG P T) ⟨A, inferInstance, inferInstance, alg, halg, rfl⟩

lemma opSup_nonneg (Ω : BaseModel) (G : Game Ω.space) (P T : ℕ) : 0 ≤ opSup Ω G P T := by
  apply Real.sSup_nonneg
  rintro x ⟨A, _, _, alg, halg, rfl⟩
  exact opNorm_nonneg' _

lemma const_mem_L0 (Ω : BaseModel) (c : ℂ) :
    (toLp 2 (fun _ : Ω.space.F => c) : EuclideanSpace ℂ Ω.space.F) ∈ Ω.L 0 := by
  cases Ω with
  | qrom N M hN hM =>
    show (toLp 2 (fun _ : Fin N → Fin M => c) : EuclideanSpace ℂ (Fin N → Fin M)) ∈ funL N M 0
    set D0 : Fin N → Fin M := fun _ => ⟨0, hM⟩
    have hmem : fourierState N M D0 ∈ funL N M 0 :=
      Submodule.subset_span ⟨⟨D0, by simp [dbSize, D0]⟩, rfl⟩
    set κ : ℂ := ((Real.sqrt ((M : ℝ) ^ N))⁻¹ : ℂ)
    have hfs : fourierState N M D0 = toLp 2 (fun _ => κ) := by
      unfold fourierState; congr 1; funext H; simp [omega, D0, κ]
    have hne : κ ≠ 0 := by
      have h1 : (0 : ℝ) < (M : ℝ) ^ N := pow_pos (by exact_mod_cast hM) N
      have : (0 : ℝ) < Real.sqrt ((M : ℝ) ^ N) := Real.sqrt_pos.mpr h1
      simp [κ, this.ne']
    have : (toLp 2 (fun _ : Fin N → Fin M => c) : EuclideanSpace ℂ (Fin N → Fin M)) =
        (c / κ) • fourierState N M D0 := by
      rw [hfs]; ext H; simp [div_mul_cancel₀ c hne]
    rw [this]; exact Submodule.smul_mem _ _ hmem
  | qrpm N hN =>
    show (toLp 2 (fun _ : Equiv.Perm (Fin N) => c) : EuclideanSpace ℂ (Equiv.Perm (Fin N))) ∈
      permL N 0
    set α0 : Fin N → Option (Fin N) := fun _ => none
    have hpp : IsPartialPerm α0 := by intro x y z h; simp [α0] at h
    have hsz : ppSize α0 = 0 := by simp [ppSize, α0]
    have hmem : vState N α0 ∈ permL N 0 :=
      Submodule.subset_span ⟨⟨α0, hpp, by rw [hsz]⟩, rfl⟩
    set κ : ℂ := ((Real.sqrt ((Nat.factorial N : ℕ) : ℝ))⁻¹ : ℂ)
    have hcons : ∀ H, ppConsistent α0 H := by intro H x z h; simp [α0] at h
    have hfs : vState N α0 = toLp 2 (fun _ => κ) := by
      unfold vState; congr 1; funext H; simp [hcons H, hsz, κ]
    have hne : κ ≠ 0 := by
      have h1 : (0 : ℝ) < ((Nat.factorial N : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos N
      have : (0 : ℝ) < Real.sqrt ((Nat.factorial N : ℕ) : ℝ) := Real.sqrt_pos.mpr h1
      simp [κ, this.ne']
    have : (toLp 2 (fun _ : Equiv.Perm (Fin N) => c) : EuclideanSpace ℂ (Equiv.Perm (Fin N))) =
        (c / κ) • vState N α0 := by
      rw [hfs]; ext H; simp [div_mul_cancel₀ c hne]
    rw [this]; exact Submodule.smul_mem _ _ hmem

/-- `|Ω_F⟩ ⊗ |a⟩` -/
noncomputable def v0 (F A : Type) [Fintype F] [DecidableEq A] (a : A) : F × A → ℂ :=
  fun p => if p.2 = a then ((Real.sqrt (Fintype.card F : ℝ))⁻¹ : ℂ) else 0

lemma v0_InL (Ω : BaseModel) {A : Type} [DecidableEq A] (a : A) :
    InL Ω 0 (v0 Ω.space.F A a) := by
  intro b
  by_cases h : b = a
  · simp only [v0, h, if_true]; exact const_mem_L0 Ω _
  · simp only [v0, h, if_false]; exact const_mem_L0 Ω 0

lemma normSq_unifc (F : Type) [Fintype F] [Nonempty F] :
    Complex.normSq ((Real.sqrt (Fintype.card F : ℝ))⁻¹ : ℂ) = 1 / (Fintype.card F : ℝ) := by
  have h0 : (0 : ℝ) ≤ (Fintype.card F : ℝ) := by positivity
  rw [map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt h0, one_div]

lemma normSq_v0 (F A : Type) [Fintype F] [Nonempty F] [Fintype A] [DecidableEq A] (a : A) :
    normSq (v0 F A a) = 1 := by
  rw [normSq_prod']
  have : ∀ H : F, normSq (fun z => v0 F A a (H, z)) = 1 / (Fintype.card F : ℝ) := by
    intro H
    unfold normSq v0
    simp only [apply_ite Complex.normSq, map_zero]
    rw [Finset.sum_ite_eq' Finset.univ a, if_pos (Finset.mem_univ _), normSq_unifc]
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  field_simp

section Moments2

variable {Ω : BaseModel} (G : Game Ω.space) {T : ℕ} {A : Type} [Fintype A] [DecidableEq A]
  (alg : OnlineAlg G.Pub T A)

/-- `M_E^k (|Ω_F⟩ ⊗ |a⟩)` -/
noncomputable def vk (a : A) : ℕ → (Ω.space.F × A → ℂ)
  | 0 => v0 Ω.space.F A a
  | k + 1 => purOp G alg *ᵥ vk a k

lemma vk_apply (a : A) (k : ℕ) (p : Ω.space.F × A) :
    vk G alg a k p =
      ((Real.sqrt (Fintype.card Ω.space.F : ℝ))⁻¹ : ℂ) * ((gameOp G alg p.1) ^ k) p.2 a := by
  induction k generalizing p with
  | zero =>
    simp only [vk, v0, pow_zero, one_apply]
    split_ifs <;> simp
  | succ k ih =>
    show (purOp G alg *ᵥ vk G alg a k) p = _
    rw [purOp_mulVec]
    simp only [act, ih, pow_succ', Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro z _; ring

lemma vk_InL (a : A) (k : ℕ) : InL Ω (k * G.r T) (vk G alg a k) := by
  induction k with
  | zero =>
    show InL Ω (0 * G.r T) (v0 Ω.space.F A a)
    rw [zero_mul]; exact v0_InL Ω a
  | succ k ih =>
    have := purOp_InL G alg _ _ ih
    rwa [show k * G.r T + G.r T = (k + 1) * G.r T by ring] at this

lemma normSq_vk (hE : ∀ H, (gameOp G alg H).IsHermitian) (a : A) (k : ℕ) :
    normSq (vk G alg a k) =
      (1 / (Fintype.card Ω.space.F : ℝ)) * ∑ H, (((gameOp G alg H) ^ (2 * k)) a a).re := by
  rw [normSq_prod', Finset.mul_sum]
  apply Finset.sum_congr rfl; intro H _
  unfold normSq
  simp only [vk_apply, Complex.normSq_mul, normSq_unifc]
  rw [← Finset.mul_sum]
  congr 1
  have hk : (gameOp G alg H) ^ (2 * k) = ((gameOp G alg H) ^ k)ᴴ * (gameOp G alg H) ^ k := by
    rw [conjTranspose_pow, (hE H).eq, ← pow_add, two_mul]
  rw [hk, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [conjTranspose_apply, Complex.normSq_apply]
  simp [Complex.mul_re]

end Moments2

end CX

namespace CX

section T1

variable {Ω : BaseModel} {A : Type} [Fintype A] [DecidableEq A] {P : ℕ}

lemma offline_state_eq (off : Offline Ω.space A P) :
    off.state = act (fun H => off.circ.run H)
      (v0 Ω.space.F (A × (off.Z × Bool)) (off.a0, (off.z0, false))) := by
  funext p
  simp only [Offline.state, act, v0, mulVec, dotProduct, ket, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

lemma offline_state_InL (off : Offline Ω.space A P) : InL Ω P off.state := by
  rw [offline_state_eq]
  have h := (good_runTo Ω off.circ off.p).1 0 _ (v0_InL Ω (off.a0, (off.z0, false)))
  exact h.mono (by have := off.hp; omega)

lemma postState_slice_mem (off : Offline Ω.space A P) (a : A) (zb : off.Z × Bool) :
    (toLp 2 (fun H => off.postState ((H, a), zb)) : EuclideanSpace ℂ Ω.space.F) ∈ Ω.L P := by
  have hs := offline_state_InL off (a, zb)
  by_cases hb : zb.2 = false
  · have : (toLp 2 (fun H => off.postState ((H, a), zb)) : EuclideanSpace ℂ Ω.space.F) =
        (((Real.sqrt off.postProb : ℝ) : ℂ)⁻¹) • toLp 2 (fun H => off.state (H, (a, zb))) := by
      ext H; simp [Offline.postState, hb, div_eq_inv_mul]
    rw [this]; exact Submodule.smul_mem _ _ hs
  · have : (toLp 2 (fun H => off.postState ((H, a), zb)) : EuclideanSpace ℂ Ω.space.F) = 0 := by
      ext H; simp [Offline.postState, hb]
    rw [this]; exact Submodule.zero_mem _

lemma tensor2_fix {Z : Type} [Fintype Z] [DecidableEq Z] (ψ : (Ω.space.F × A) × Z → ℂ)
    (h : ∀ a z, (toLp 2 (fun H => ψ ((H, a), z)) : EuclideanSpace ℂ Ω.space.F) ∈ Ω.L P) :
    tensorId Z (tensorId A (Ω.projLe P)) *ᵥ ψ = ψ := by
  funext p
  obtain ⟨⟨H, a⟩, z⟩ := p
  rw [tensorId_mulVec_apply, tensorId_mulVec_apply, BaseModel.projLe, projMat_mulVec]
  have := Submodule.starProjection_eq_self_iff.mpr (h a z)
  simp only at this ⊢
  rw [this]

lemma tensorId_mul' {ι Z : Type} [Fintype ι] [Fintype Z] [DecidableEq Z] (X Y : Matrix ι ι ℂ) :
    tensorId Z (X * Y) = tensorId Z X * tensorId Z Y := by
  unfold tensorId
  rw [← Matrix.mul_kronecker_mul, mul_one]

lemma tensorId_isHermitian' {ι Z : Type} [DecidableEq Z] (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    (tensorId Z X).IsHermitian := by
  unfold tensorId Matrix.IsHermitian
  rw [conjTranspose_kronecker, conjTranspose_one, hX.eq]

lemma opNorm_tensorId_le {ι Z : Type} [Fintype ι] [DecidableEq ι] [Fintype Z] [DecidableEq Z]
    (Y : Matrix ι ι ℂ) : opNorm (tensorId Z Y) ≤ opNorm Y := by
  apply opNorm_le_of _ _ (opNorm_nonneg' Y)
  intro v
  rw [normSq_prod, normSq_prod, Finset.mul_sum]
  apply Finset.sum_le_sum; intro z _
  have : (fun i => (tensorId Z Y *ᵥ v) (i, z)) = Y *ᵥ (fun i => v (i, z)) := by
    funext i; rw [tensorId_mulVec_apply]
  rw [this, normSq_eq_norm_sq, normSq_eq_norm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_mulVec_le _ _) 2

lemma normSq_postState (off : Offline Ω.space A P) (hpp : 0 < off.postProb) :
    normSq off.postState = 1 := by
  unfold normSq
  have hs : ((Real.sqrt off.postProb : ℝ) : ℂ) ≠ 0 := by
    have := Real.sqrt_pos.mpr hpp; exact_mod_cast this.ne'
  have key : ∀ (H : Ω.space.F) (a : A) (z : off.Z),
      ∑ b : Bool, Complex.normSq (off.postState ((H, a), (z, b))) =
        Complex.normSq (off.state (H, (a, (z, false)))) / off.postProb := by
    intro H a z
    rw [Fintype.sum_bool]
    simp only [Offline.postState, Bool.true_eq_false, if_false, if_true, map_zero, zero_add]
    rw [Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt hpp.le]
  simp only [Fintype.sum_prod_type, key]
  simp only [← Finset.sum_div]
  rw [div_eq_one_iff_eq hpp.ne']
  rfl

lemma expect_tensor_le {Z : Type} [Fintype Z] [DecidableEq Z]
    (M : Matrix (Ω.space.F × A) (Ω.space.F × A) ℂ) (ψ : (Ω.space.F × A) × Z → ℂ)
    (hψ : tensorId Z (tensorId A (Ω.projLe P)) *ᵥ ψ = ψ) :
    ‖expect (tensorId Z M) ψ‖ ≤ sizeNorm (Ω.projLe P) M * normSq ψ := by
  have hH := tensorId_isHermitian' (Z := Z) _ (tensorId_projLe_isHermitian Ω P A)
  rw [← expect_sandwich _ _ hH ψ hψ, ← tensorId_mul', ← tensorId_mul']
  calc _ ≤ opNorm (tensorId Z (tensorId A (Ω.projLe P) * M * tensorId A (Ω.projLe P))) *
        normSq ψ := expect_norm_le _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (opNorm_tensorId_le _) (normSq_nonneg' _)

/-- upper bound: every bit-fixing advantage is at most the size-restricted norm -/
lemma bf_le_sizeNorm (G : Game Ω.space) (hG : G.WF) {T : ℕ} (alg : OnlineAlg G.Pub T A)
    (halg : alg.WF) (off : Offline Ω.space A P) (hoff : off.WF) (hpp : 0 < off.postProb) :
    advOf G.kind (winBF G alg off) ≤ sizeNorm (Ω.projLe P) (purOp G alg) := by
  rw [(theorem_3_3 Ω.space G hG T A alg halg).2.2.2 P off hoff hpp]
  have hfix := tensor2_fix off.postState (postState_slice_mem off)
  have := expect_tensor_le (purOp G alg) off.postState hfix
  rwa [normSq_postState off hpp, mul_one] at this

end T1

end CX

namespace CX

lemma normSq_cast_eq {n : Type} [Fintype n] (v : n → ℂ) : ((normSq v : ℝ) : ℂ) = star v ⬝ᵥ v := by
  simp only [normSq, dotProduct, Pi.star_apply]
  push_cast
  apply Finset.sum_congr rfl; intro i _
  rw [Complex.normSq_eq_conj_mul_self]; rfl

lemma normSq_unitary_mulVec {n : Type} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (hU : star U * U = 1) (x : n → ℂ) : normSq (U *ᵥ x) = normSq x := by
  have h : star (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = star x ⬝ᵥ x := by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← star_eq_conjTranspose, hU, vecMul_one]
  have := (normSq_cast_eq (U *ᵥ x)).trans (h.trans (normSq_cast_eq x).symm)
  exact_mod_cast this

lemma exists_top_eig {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (Y : Matrix ι ι ℂ)
    (hY : Y.IsHermitian) :
    ∃ (v : ι → ℂ) (l : ℝ), normSq v = 1 ∧ Y *ᵥ v = (l : ℂ) • v ∧ opNorm Y ≤ |l| := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => |hY.eigenvalues i|)
    Finset.univ_nonempty
  refine ⟨ofLp (hY.eigenvectorBasis i0), hY.eigenvalues i0, ?_, ?_, ?_⟩
  · rw [normSq_eq_norm_sq, toLp_ofLp, hY.eigenvectorBasis.orthonormal.1 i0, one_pow]
  · rw [hY.mulVec_eigenvectorBasis i0]
    ext j; simp
  · apply opNorm_le_of _ _ (abs_nonneg _)
    intro x
    set U : Matrix ι ι ℂ := (hY.eigenvectorUnitary : Matrix ι ι ℂ)
    have hU : U ∈ unitaryGroup ι ℂ := hY.eigenvectorUnitary.2
    have hspec : Y = U * diagonal (RCLike.ofReal ∘ hY.eigenvalues) * star U := by
      have := hY.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at this; exact this
    have hUU : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
    have hsU : star (star U) * star U = 1 := by rw [star_star]; exact mem_unitaryGroup_iff.mp hU
    have e1 : Y *ᵥ x = U *ᵥ (diagonal (RCLike.ofReal ∘ hY.eigenvalues) *ᵥ (star U *ᵥ x)) := by
      have : Y *ᵥ x = (U * diagonal (RCLike.ofReal ∘ hY.eigenvalues) * star U) *ᵥ x := by
        rw [← hspec]
      rw [this, mulVec_mulVec, mulVec_mulVec]
    rw [e1, normSq_unitary_mulVec U hUU, ← normSq_unitary_mulVec (star U) hsU x]
    unfold normSq
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    rw [mulVec_diagonal, Complex.normSq_mul]
    apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
    have h1 := hi0 i (Finset.mem_univ _)
    have h2 : Complex.normSq ((RCLike.ofReal ∘ hY.eigenvalues) i : ℂ) = |hY.eigenvalues i| ^ 2 := by
      simp [Complex.normSq_ofReal, sq]
    rw [h2]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2

/-! ### unitaries -/

lemma vecMulVec_mulVec' {n : Type} [Fintype n] (a b c : n → ℂ) :
    vecMulVec a b *ᵥ c = (b ⬝ᵥ c) • a := by
  ext i
  simp only [vecMulVec_apply, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _; ring

lemma reflection_unitary {n : Type} [Fintype n] [DecidableEq n] (w : n → ℂ)
    (hw : star w ⬝ᵥ w = 2) : (1 - vecMulVec w (star w)) ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff]
  have hst : star (1 - vecMulVec w (star w)) = 1 - vecMulVec w (star w) := by
    rw [star_sub, star_one]
    congr 1
    ext i j
    simp [star_apply, vecMulVec_apply, mul_comm]
  have hXX : vecMulVec w (star w) * vecMulVec w (star w) = (2 : ℂ) • vecMulVec w (star w) := by
    ext i j
    simp only [mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← hw]
    simp only [dotProduct, Pi.star_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [hst, sub_mul, mul_sub, mul_sub, mul_one, one_mul, mul_one, hXX, two_smul]
  abel

lemma reflection_apply {n : Type} [Fintype n] [DecidableEq n] (e φ : n → ℂ)
    (hee : star e ⬝ᵥ e = 1) (hφe : star φ ⬝ᵥ e = 0) :
    (1 - vecMulVec (e - φ) (star (e - φ))) *ᵥ e = φ := by
  rw [sub_mulVec, one_mulVec, vecMulVec_mulVec', star_sub, sub_dotProduct, hee, hφe, sub_zero,
    one_smul]
  abel

lemma reflection_norm {n : Type} [Fintype n] (e φ : n → ℂ) (hee : star e ⬝ᵥ e = 1)
    (hφφ : star φ ⬝ᵥ φ = 1) (hφe : star φ ⬝ᵥ e = 0) (heφ : star e ⬝ᵥ φ = 0) :
    star (e - φ) ⬝ᵥ (e - φ) = 2 := by
  rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hee, hφφ, hφe, heφ]
  norm_num

/-- the permutation matrix of `σ` -/
def permMat {n : Type} [DecidableEq n] (σ : n → n) : Matrix n n ℂ :=
  fun x y => if x = σ y then 1 else 0

lemma permMat_unitary {n : Type} [Fintype n] [DecidableEq n] (σ : n → n)
    (hσ : Function.Injective σ) : permMat σ ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff']
  ext x y
  simp only [mul_apply, star_apply, permMat, one_apply]
  simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, hσ.eq_iff]

lemma one_kron_unitary {A n : Type} [Fintype A] [DecidableEq A] [Fintype n] [DecidableEq n]
    (W : Matrix n n ℂ) (hW : W ∈ unitaryGroup n ℂ) :
    Matrix.kroneckerMap (· * ·) (1 : Matrix A A ℂ) W ∈ unitaryGroup (A × n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, mul_one, ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hW,
    one_kronecker_one]

end CX

namespace CX

/-! ### generators: products of phase values -/

/-- `H ↦ ∏_{i<k} ω^{u_i H(x_i)}` for a query list `Q` -/
noncomputable def gen (Ω : OracleSpace) {k : ℕ} (Q : Fin k → Ω.X × Fin Ω.m) :
    EuclideanSpace ℂ Ω.F :=
  toLp 2 (fun H => ∏ i, Ω.phase H (Q i))

/-- span of the `k`-query phase products -/
noncomputable def Rk (Ω : OracleSpace) (k : ℕ) : Submodule ℂ (EuclideanSpace ℂ Ω.F) :=
  Submodule.span ℂ (Set.range (gen Ω (k := k)))

lemma mul_phase_mem (Ω : OracleSpace) {k : ℕ} (f : EuclideanSpace ℂ Ω.F) (hf : f ∈ Rk Ω k)
    (q : Ω.X × Fin Ω.m) :
    (toLp 2 (fun H => ofLp f H * Ω.phase H q) : EuclideanSpace ℂ Ω.F) ∈ Rk Ω (k + 1) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Q, rfl⟩ := hx
    refine Submodule.subset_span ⟨Fin.snoc Q q, ?_⟩
    ext H; simp [gen, Fin.prod_univ_castSucc]
  | zero =>
    have : (toLp 2 (fun H => ofLp (0 : EuclideanSpace ℂ Ω.F) H * Ω.phase H q) :
        EuclideanSpace ℂ Ω.F) = 0 := by ext H; simp
    rw [this]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have : (toLp 2 (fun H => ofLp (x + y) H * Ω.phase H q) : EuclideanSpace ℂ Ω.F) =
        toLp 2 (fun H => ofLp x H * Ω.phase H q) + toLp 2 (fun H => ofLp y H * Ω.phase H q) := by
      ext H; simp [add_mul]
    rw [this]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have : (toLp 2 (fun H => ofLp (c • x) H * Ω.phase H q) : EuclideanSpace ℂ Ω.F) =
        c • toLp 2 (fun H => ofLp x H * Ω.phase H q) := by
      ext H; simp [mul_assoc]
    rw [this]; exact Submodule.smul_mem _ _ hx

lemma phase_zero_label (Ω : OracleSpace) (H : Ω.F) (x : Ω.X) (h0 : 0 < Ω.m) :
    Ω.phase H (x, ⟨0, h0⟩) = 1 := by
  simp [OracleSpace.phase, omega]

lemma Rk_succ_le (Ω : OracleSpace) (k : ℕ) : Rk Ω k ≤ Rk Ω (k + 1) := by
  intro f hf
  have h0 : 0 < Ω.m := Fin.pos Ω.q0.2
  have := mul_phase_mem Ω f hf (Ω.q0.1, ⟨0, h0⟩)
  simp only [phase_zero_label Ω _ _ h0, mul_one, toLp_ofLp] at this
  exact this

lemma Rk_mono (Ω : OracleSpace) {k P : ℕ} (h : k ≤ P) : Rk Ω k ≤ Rk Ω P := by
  induction P with
  | zero => obtain rfl : k = 0 := by omega
            exact le_rfl
  | succ P ih =>
    rcases Nat.lt_or_ge k (P + 1) with hk | hk
    · exact (ih (by omega)).trans (Rk_succ_le Ω P)
    · obtain rfl : k = P + 1 := by omega
      exact le_rfl

lemma prod_mem_Rk (Ω : OracleSpace) (s : Finset Ω.X) (c : Ω.X → Ω.F → ℂ)
    (hc : ∀ x k (f : EuclideanSpace ℂ Ω.F), f ∈ Rk Ω k →
      (toLp 2 (fun H => ofLp f H * c x H) : EuclideanSpace ℂ Ω.F) ∈ Rk Ω (k + 1)) :
    (toLp 2 (fun H => ∏ x ∈ s, c x H) : EuclideanSpace ℂ Ω.F) ∈ Rk Ω s.card := by
  induction s using Finset.induction_on with
  | empty =>
    refine Submodule.subset_span ⟨Fin.elim0, ?_⟩
    ext H; simp only [gen, PiLp.toLp_apply, Finset.prod_empty]; exact Fin.prod_univ_zero _
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha]
    have := hc a _ _ ih
    convert this using 2
    funext H
    rw [Finset.prod_insert ha, mul_comm]

lemma omega_add' (m a b : ℕ) : omega m (a + b) = omega m a * omega m b := by
  unfold omega; push_cast; rw [← Complex.exp_add]; congr 1; ring

lemma omega_zero' (m : ℕ) : omega m 0 = 1 := by simp [omega]

lemma omega_sum' {ι : Type} (m : ℕ) (s : Finset ι) (a : ι → ℕ) :
    omega m (∑ i ∈ s, a i) = ∏ i ∈ s, omega m (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [omega_zero']
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, omega_add', ih]

lemma funL_le_Rk (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (P : ℕ) :
    funL N M P ≤ Rk (qromSpace N M hN hM) P := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨D, hD⟩, rfl⟩
  dsimp only
  set s := Finset.univ.filter (fun x => (D x : ℕ) ≠ 0) with hs
  have h1 := prod_mem_Rk (qromSpace N M hN hM) s
    (fun x H => (qromSpace N M hN hM).phase H (x, D x))
    (fun x k f hf => mul_phase_mem _ f hf _)
  have h2 : s.card ≤ P := hD
  set κ : ℂ := ((Real.sqrt ((M : ℝ) ^ N))⁻¹ : ℂ)
  have h3 : fourierState N M D = κ • (toLp 2 (fun H => ∏ x ∈ s,
      (qromSpace N M hN hM).phase H (x, D x)) : EuclideanSpace ℂ (Fin N → Fin M)) := by
    unfold fourierState
    ext H
    simp only [PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
    congr 1
    rw [omega_sum']
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x => (D x : ℕ) ≠ 0)]
    rw [Finset.prod_eq_one (s := Finset.univ.filter (fun x => ¬ (D x : ℕ) ≠ 0)), mul_one]
    · rfl
    · intro x hx
      simp only [Finset.mem_filter, not_not] at hx
      rw [hx.2, zero_mul, omega_zero']
  have key : fourierState N M D ∈ Rk (qromSpace N M hN hM) P := by
    rw [h3]; exact Submodule.smul_mem _ _ (Rk_mono _ h2 h1)
  exact key

/-- orthogonality of characters: `Σ_u ω_N^{u k} = 0` unless `N ∣ k` -/
lemma omega_geom_sum (N k : ℕ) (hN : 0 < N) (hk : ¬ N ∣ k) :
    ∑ u : Fin N, omega N ((u : ℕ) * k) = 0 := by
  set ζ := omega N k
  have hpow : ∀ u : ℕ, omega N (u * k) = ζ ^ u := by
    intro u; unfold ζ omega; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hζN : ζ ^ N = 1 := by
    rw [← hpow]; unfold omega
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((N * k : ℕ) : ℂ) / (N : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp]
    exact Complex.exp_nat_mul_two_pi_mul_I k
  have hζ1 : ζ ≠ 1 := by
    intro h
    unfold ζ omega at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have h2 : (k : ℂ) = n * N := by
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h' : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = (2 * Real.pi * Complex.I) * (n * N) := by
        rw [div_eq_iff hN'] at hn; rw [hn]; ring
      exact mul_left_cancel₀ hpi h'
    have h3 : (k : ℤ) = n * N := by exact_mod_cast h2
    apply hk
    have : (N : ℤ) ∣ (k : ℤ) := ⟨n, by rw [h3]; ring⟩
    exact_mod_cast this
  rw [Fin.sum_univ_eq_sum_range (fun u => omega N (u * k)) N]
  simp only [hpow]
  rw [geom_sum_eq hζ1, hζN, sub_self, zero_div]

lemma indicator_eq_sum (N : ℕ) (hN : 0 < N) (h z : Fin N) :
    (if h = z then (1 : ℂ) else 0) =
      ∑ u : Fin N, ((1 / (N : ℂ)) * omega N ((u : ℕ) * (N - (z : ℕ)))) *
        omega N ((u : ℕ) * (h : ℕ)) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hcomb : ∀ u : Fin N, ((1 / (N : ℂ)) * omega N ((u : ℕ) * (N - (z : ℕ)))) *
      omega N ((u : ℕ) * (h : ℕ)) = (1 / (N : ℂ)) * omega N ((u : ℕ) * (N - (z : ℕ) + h)) := by
    intro u; rw [mul_assoc, ← omega_add']; congr 2; ring
  simp only [hcomb]
  rw [← Finset.mul_sum]
  have hz := z.2
  have hh := h.2
  by_cases hhz : h = z
  · subst hhz
    rw [if_pos rfl]
    have : ∀ u : Fin N, omega N ((u : ℕ) * (N - (h : ℕ) + h)) = 1 := by
      intro u
      rw [show N - (h : ℕ) + h = N by omega]
      unfold omega
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (((u : ℕ) * N : ℕ) : ℂ) / (N : ℂ) =
        ((u : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp]
      exact Complex.exp_nat_mul_two_pi_mul_I _
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  · rw [if_neg hhz, omega_geom_sum N _ hN, mul_zero]
    intro hd
    obtain ⟨c, hc⟩ := hd
    have hne : (h : ℕ) ≠ z := fun e => hhz (Fin.ext e)
    rcases Nat.lt_or_ge c 2 with hc2 | hc2
    · interval_cases c <;> omega
    · have : N * 2 ≤ N * c := Nat.mul_le_mul_left N hc2
      omega

lemma permL_le_Rk (N : ℕ) (hN : 0 < N) (P : ℕ) : permL N P ≤ Rk (qrpmSpace N hN) P := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨α, hα, hsz⟩, rfl⟩
  dsimp only
  classical
  set s := Finset.univ.filter (fun x => (α x).isSome) with hs
  set zf : Fin N → Fin N := fun x => (α x).getD ⟨0, hN⟩
  let c : Fin N → Equiv.Perm (Fin N) → ℂ := fun x H =>
    ∑ u : Fin N, ((1 / (N : ℂ)) * omega N ((u : ℕ) * (N - (zf x : ℕ)))) *
      (qrpmSpace N hN).phase H (x, u)
  have hc : ∀ x k (f : EuclideanSpace ℂ (Equiv.Perm (Fin N))), f ∈ Rk (qrpmSpace N hN) k →
      (toLp 2 (fun H => ofLp f H * c x H) : EuclideanSpace ℂ _) ∈ Rk (qrpmSpace N hN) (k + 1) := by
    intro x k f hf
    have : (toLp 2 (fun H => ofLp f H * c x H) : EuclideanSpace ℂ (Equiv.Perm (Fin N))) =
        ∑ u : Fin N, ((1 / (N : ℂ)) * omega N ((u : ℕ) * (N - (zf x : ℕ)))) •
          (toLp 2 (fun H => ofLp f H * (qrpmSpace N hN).phase H (x, u)) :
            EuclideanSpace ℂ (Equiv.Perm (Fin N))) := by
      ext H
      simp only [c, PiLp.toLp_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u _; ring
    rw [this]
    exact Submodule.sum_mem _ fun u _ =>
      Submodule.smul_mem _ _ (mul_phase_mem (qrpmSpace N hN) f hf (x, u))
  have h1 := prod_mem_Rk (qrpmSpace N hN) s c hc
  have h2 : s.card ≤ P := hsz
  have hcx : ∀ x H, c x H = if H x = zf x then 1 else 0 := by
    intro x H
    rw [indicator_eq_sum N hN (H x) (zf x)]
    rfl
  have hcons : ∀ H, ppConsistent α H ↔ ∀ x ∈ s, H x = zf x := by
    intro H
    constructor
    · intro hH x hx
      simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hx
      obtain ⟨z, hz⟩ := hx
      simp only [zf, hz, Option.getD_some]
      exact hH x z hz
    · intro hH x z hz
      have hx : x ∈ s := by simp [hs, hz]
      have := hH x hx
      simp only [zf, hz, Option.getD_some] at this
      exact this
  set κ : ℂ := ((Real.sqrt ((Nat.factorial (N - ppSize α) : ℕ) : ℝ))⁻¹ : ℂ)
  have h3 : vState N α = κ • (toLp 2 (fun H => ∏ x ∈ s, c x H) :
      EuclideanSpace ℂ (Equiv.Perm (Fin N))) := by
    unfold vState
    ext H
    simp only [PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, hcx]
    rw [Finset.prod_boole]
    by_cases hH : ppConsistent α H
    · rw [if_pos hH, if_pos ((hcons H).mp hH), mul_one]
    · rw [if_neg hH, if_neg (fun h' => hH ((hcons H).mpr h')), mul_zero]
  have key : vState N α ∈ Rk (qrpmSpace N hN) P := by
    rw [h3]; exact Submodule.smul_mem _ _ (Rk_mono _ h2 h1)
  exact key

lemma L_le_Rk (Ω : BaseModel) (P : ℕ) : Ω.L P ≤ Rk Ω.space P := by
  cases Ω with
  | qrom N M hN hM => exact funL_le_Rk N M hN hM P
  | qrpm N hN => exact permL_le_Rk N hN P

end CX

namespace CX

section T4

/-- query lists of length `P` -/
abbrev QL (Ω : BaseModel) (P : ℕ) : Type := Fin P → Ω.space.X × Fin Ω.space.m

variable (Ω : BaseModel) (P : ℕ) (A : Type) [Fintype A] [DecidableEq A]

/-- register `A ⊗ Z ⊗ B` with `Z = Option (QL)` -/
abbrev Rg : Type := A × (Option (QL Ω P) × Bool)

noncomputable def qlab (i : ℕ) (r : Rg Ω P A) : Ω.space.X × Fin Ω.space.m :=
  r.2.1.elim Ω.space.q0 (fun Q => if h : i < P then Q ⟨i, h⟩ else Ω.space.q0)

noncomputable def nQ : ℂ := ((Real.sqrt (Fintype.card (QL Ω P) : ℝ))⁻¹ : ℂ)

noncomputable def w2v : Option (QL Ω P) × Bool → ℂ :=
  fun zb => if zb.2 = false then zb.1.elim 1 (fun _ => -(nQ Ω P)) else 0

def sig : Option (QL Ω P) × Bool → Option (QL Ω P) × Bool :=
  fun zb => (zb.1, if zb.1 = none then zb.2 else !zb.2)

lemma sig_sig (zb : Option (QL Ω P) × Bool) : sig Ω P (sig Ω P zb) = zb := by
  obtain ⟨z, b⟩ := zb
  cases z <;> simp [sig]

noncomputable def Wp : Matrix (Option (QL Ω P) × Bool) (Option (QL Ω P) × Bool) ℂ :=
  permMat (sig Ω P) * (1 - vecMulVec (w2v Ω P) (star (w2v Ω P)))

noncomputable def Wfull : Matrix (Rg Ω P A) (Rg Ω P A) ℂ :=
  kroneckerMap (· * ·) (1 : Matrix A A ℂ) (Wp Ω P)

lemma nQ_star : star (nQ Ω P) = nQ Ω P := by
  simp [nQ, Complex.conj_ofReal]

lemma nQ_normSq_sum : ∑ _Q : QL Ω P, star (nQ Ω P) * nQ Ω P = 1 := by
  haveI : Nonempty (QL Ω P) := ⟨fun _ => Ω.space.q0⟩
  rw [nQ_star, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (Fintype.card (QL Ω P) : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [nQ]
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
  rw [show (((Fintype.card (QL Ω P) : ℕ) : ℝ) : ℂ) = ((Fintype.card (QL Ω P) : ℕ) : ℂ) by
    push_cast; rfl]
  exact mul_inv_cancel₀ (by exact_mod_cast hpos.ne')

lemma w2v_norm : star (w2v Ω P) ⬝ᵥ (w2v Ω P) = 2 := by
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Fintype.sum_option,
    Fintype.sum_bool, w2v]
  simp only [Bool.true_eq_false, if_false, if_true, star_zero, mul_zero, zero_add,
    Option.elim_none, Option.elim_some, star_one, mul_one, star_neg, neg_mul, mul_neg, neg_neg]
  rw [nQ_normSq_sum]; norm_num

lemma Wp_unitary : Wp Ω P ∈ unitaryGroup (Option (QL Ω P) × Bool) ℂ := by
  unfold Wp
  refine Submonoid.mul_mem _ (permMat_unitary _ ?_) (reflection_unitary _ (w2v_norm Ω P))
  intro x y hxy
  have := congrArg (sig Ω P) hxy
  rwa [sig_sig, sig_sig] at this

lemma Wfull_unitary : Wfull Ω P A ∈ unitaryGroup (Rg Ω P A) ℂ :=
  one_kron_unitary (Wp Ω P) (Wp_unitary Ω P)

lemma Wp_entry (z : Option (QL Ω P)) (Q : QL Ω P) :
    Wp Ω P (z, false) (some Q, false) = if z = none then nQ Ω P else 0 := by
  unfold Wp
  rw [Matrix.mul_apply, Finset.sum_eq_single (sig Ω P (z, false))]
  · rw [show permMat (sig Ω P) (z, false) (sig Ω P (z, false)) = 1 by
      simp [permMat, sig_sig]]
    rw [one_mul, Matrix.sub_apply, one_apply, vecMulVec_apply]
    cases z with
    | none => simp [sig, w2v, nQ_star]
    | some Q' => simp [sig, w2v]
  · intro k _ hk
    have : permMat (sig Ω P) (z, false) k = 0 := by
      simp only [permMat]
      rw [if_neg]
      intro h
      apply hk
      rw [h, sig_sig]
    rw [this, zero_mul]
  · simp

lemma Wfull_mulVec (y : Rg Ω P A → ℂ)
    (hy : ∀ a zb, (zb.1 = none ∨ zb.2 = true) → y (a, zb) = 0) (a : A)
    (z : Option (QL Ω P)) :
    (Wfull Ω P A *ᵥ y) (a, (z, false)) =
      if z = none then nQ Ω P * ∑ Q, y (a, (some Q, false)) else 0 := by
  have h1 : (Wfull Ω P A *ᵥ y) (a, (z, false)) = ∑ zb, Wp Ω P (z, false) zb * y (a, zb) := by
    simp only [Wfull, mulVec, dotProduct]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
    · simp [kroneckerMap_apply, one_apply]
    · intro b _ hb; apply Finset.sum_eq_zero; intro zb _
      simp [kroneckerMap_apply, one_apply, Ne.symm hb]
    · simp
  rw [h1, Fintype.sum_prod_type, Fintype.sum_option]
  simp only [Fintype.sum_bool]
  rw [hy a (none, true) (Or.inl rfl), hy a (none, false) (Or.inl rfl)]
  simp only [mul_zero, zero_add]
  have h2 : ∀ Q : QL Ω P, y (a, (some Q, true)) = 0 := fun Q => hy a _ (Or.inr rfl)
  simp only [h2, mul_zero, zero_add, Wp_entry]
  split_ifs
  · rw [Finset.mul_sum]
  · simp

/-- the offline circuit: prepare with `Rp`, `P` queries, then erase with `Wfull` -/
noncomputable def offCirc (Rp : Matrix (Rg Ω P A) (Rg Ω P A) ℂ) : QCirc Ω.space (Rg Ω P A) P where
  U := fun i => if i = 0 then (if P = 0 then Wfull Ω P A * Rp else Rp) else
    if i = P then Wfull Ω P A else 1
  q := qlab Ω P A

lemma offCirc_runTo (Rp : Matrix (Rg Ω P A) (Rg Ω P A) ℂ) (H : Ω.space.F) (k : ℕ) (hk : k ≤ P) :
    (offCirc Ω P A Rp).runTo H k = (if k = P then Wfull Ω P A else 1) *
      diagonal (fun r => ∏ i ∈ Finset.range k, Ω.space.phase H (qlab Ω P A i r)) * Rp := by
  induction k with
  | zero =>
    simp only [QCirc.runTo, offCirc, if_true, Finset.range_zero, Finset.prod_empty, diagonal_one,
      mul_one]
    by_cases h : P = 0
    · simp [h]
    · simp [h, Ne.symm h]
  | succ k ih =>
    have hk' : k ≠ P := by omega
    rw [QCirc.runTo, ih (by omega), if_neg hk', one_mul]
    simp only [offCirc, Nat.succ_ne_zero, if_false, OracleSpace.phaseOp]
    rw [← mul_assoc, mul_assoc _ (diagonal _) (diagonal _), diagonal_mul_diagonal]
    congr 3
    funext r
    rw [Finset.prod_range_succ, mul_comm]

/-- the offline phase built from `Rp` -/
noncomputable def offOf (a0 : A) (Rp : Matrix (Rg Ω P A) (Rg Ω P A) ℂ) : Offline Ω.space A P where
  Z := Option (QL Ω P)
  a0 := a0
  z0 := none
  p := P
  hp := le_rfl
  circ := offCirc Ω P A Rp

lemma offOf_WF (a0 : A) (Rp : Matrix (Rg Ω P A) (Rg Ω P A) ℂ)
    (hRp : Rp ∈ unitaryGroup (Rg Ω P A) ℂ) : (offOf Ω P A a0 Rp).WF := by
  intro i _
  show (offCirc Ω P A Rp).U i ∈ unitaryGroup (Rg Ω P A) ℂ
  simp only [offCirc]
  split_ifs
  · exact Submonoid.mul_mem _ (Wfull_unitary Ω P A) hRp
  · exact hRp
  · exact Wfull_unitary Ω P A
  · exact Submonoid.one_mem _

end T4

end CX

namespace CX

lemma expect_embed {ι Z : Type} [Fintype ι] [Fintype Z] [DecidableEq Z] (M : Matrix ι ι ℂ)
    (ψ : ι → ℂ) (z0 : Z) :
    expect (tensorId Z M) (fun p : ι × Z => if p.2 = z0 then ψ p.1 else 0) = expect M ψ := by
  unfold expect
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_eq_single z0]
  · apply Finset.sum_congr rfl; intro i _
    simp only [if_true]
    congr 1
    rw [tensorId_mulVec_apply]
    simp
  · intro z _ hz; apply Finset.sum_eq_zero; intro i _; simp [hz]
  · simp

section T4b

variable {Ω : BaseModel} {P : ℕ} {A : Type} [Fintype A] [DecidableEq A]

theorem construct (a0 : A) (ψ : Ω.space.F × A → ℂ) (hψ1 : normSq ψ = 1) (hψL : InL Ω P ψ) :
    ∃ off : Offline Ω.space A P, off.WF ∧ 0 < off.postProb ∧
      off.postState = fun p => if p.2 = (off.z0, false) then ψ p.1 else 0 := by
  have hmem : ∀ a, (toLp 2 (fun H => ψ (H, a)) : EuclideanSpace ℂ Ω.space.F) ∈
      Submodule.span ℂ (Set.range (gen Ω.space (k := P))) := fun a => L_le_Rk Ω P (hψL a)
  choose cf hcf using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hmem a)
  have hψexp : ∀ H a, ψ (H, a) = ∑ Q : QL Ω P, cf a Q * ∏ i, Ω.space.phase H (Q i) := by
    intro H a
    have := congrArg (fun v : EuclideanSpace ℂ Ω.space.F => ofLp v H) (hcf a)
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, gen, PiLp.toLp_apply] at this
    exact this.symm
  set S : ℝ := ∑ a, ∑ Q, Complex.normSq (cf a Q) with hS
  have hSnn : 0 ≤ S :=
    Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun Q _ => Complex.normSq_nonneg _))
  have hSpos : 0 < S := by
    rcases hSnn.lt_or_eq with h | h
    · exact h
    · exfalso
      have hcf0 : ∀ a Q, cf a Q = 0 := by
        intro a Q
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
          Finset.sum_nonneg (fun Q _ => Complex.normSq_nonneg (cf a Q)))).mp h.symm a
          (Finset.mem_univ _)
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun Q _ => Complex.normSq_nonneg _)).mp h1 Q
          (Finset.mem_univ _)
        exact Complex.normSq_eq_zero.mp h2
      have : normSq ψ = 0 := by simp [normSq, hψexp, hcf0]
      linarith
  set nw : ℝ := Real.sqrt S with hnw_def
  have hnw : 0 < nw := Real.sqrt_pos.mpr hSpos
  have hnwc : (nw : ℂ) ≠ 0 := by exact_mod_cast hnw.ne'
  set e0 : Rg Ω P A → ℂ := fun r => if r = (a0, (none, false)) then 1 else 0 with he0
  set φ : Rg Ω P A → ℂ := fun r => if r.2.2 = false then
    r.2.1.elim 0 (fun Q => cf r.1 Q / (nw : ℂ)) else 0 with hφ
  have hφ0 : ∀ a zb, (zb.1 = none ∨ zb.2 = true) → φ (a, zb) = 0 := by
    rintro a ⟨z, b⟩ h
    rcases h with h | h
    · simp only at h; subst h; simp [hφ]
    · simp only at h; subst h; simp [hφ]
  have hee : star e0 ⬝ᵥ e0 = 1 := by
    simp [dotProduct, he0, Finset.sum_ite_eq']
  have hφe : star φ ⬝ᵥ e0 = 0 := by
    simp only [dotProduct, he0, Pi.star_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [hφ0 a0 (none, false) (Or.inl rfl), star_zero]
  have heφ : star e0 ⬝ᵥ φ = 0 := by
    simp only [dotProduct, he0, Pi.star_apply, apply_ite star, star_one, star_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact hφ0 a0 (none, false) (Or.inl rfl)
  have hφφ : star φ ⬝ᵥ φ = 1 := by
    rw [← normSq_cast_eq]
    have : normSq φ = 1 := by
      unfold normSq
      simp only [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool, hφ]
      simp only [Bool.true_eq_false, if_false, if_true, Option.elim_none, Option.elim_some,
        map_zero, zero_add, Complex.normSq_div, Complex.normSq_ofReal]
      simp only [← Finset.sum_div]
      rw [show nw * nw = S from Real.mul_self_sqrt hSnn]
      exact div_self hSpos.ne'
    rw [this]; simp
  set Rp : Matrix (Rg Ω P A) (Rg Ω P A) ℂ := 1 - vecMulVec (e0 - φ) (star (e0 - φ)) with hRp
  have hRpU : Rp ∈ unitaryGroup (Rg Ω P A) ℂ :=
    reflection_unitary _ (reflection_norm e0 φ hee hφφ hφe heφ)
  have hRpe : Rp *ᵥ e0 = φ := reflection_apply e0 φ hee hφe
  refine ⟨offOf Ω P A a0 Rp, offOf_WF Ω P A a0 Rp hRpU, ?_⟩
  -- the final state
  set kr : ℝ := (Real.sqrt (Fintype.card Ω.space.F : ℝ))⁻¹ *
    (Real.sqrt (Fintype.card (QL Ω P) : ℝ))⁻¹ / nw with hkr
  have hFpos : (0 : ℝ) < Real.sqrt (Fintype.card Ω.space.F : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hQpos : (0 : ℝ) < Real.sqrt (Fintype.card (QL Ω P) : ℝ) := by
    haveI : Nonempty (QL Ω P) := ⟨fun _ => Ω.space.q0⟩
    exact Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hkr_pos : 0 < kr := by positivity
  have hstate : ∀ (H : Ω.space.F) (a : A) (z : Option (QL Ω P)),
      (offOf Ω P A a0 Rp).state (H, (a, (z, false))) =
      if z = none then (kr : ℂ) * ψ (H, a) else 0 := by
    intro H a z
    show ((Real.sqrt (Fintype.card Ω.space.F : ℝ))⁻¹ : ℂ) *
      ((offCirc Ω P A Rp).runTo H P *ᵥ ket (a0, (none, false))) (a, (z, false)) = _
    rw [offCirc_runTo Ω P A Rp H P le_rfl, if_pos rfl]
    have hket : (ket (a0, (none, false)) : Rg Ω P A → ℂ) = e0 := by
      funext r; simp [ket, he0]
    rw [hket, ← mulVec_mulVec, ← mulVec_mulVec, hRpe]
    rw [Wfull_mulVec Ω P A _ (fun a zb h => by rw [mulVec_diagonal, hφ0 a zb h, mul_zero]) a z]
    split_ifs with hz
    · simp only [mulVec_diagonal]
      have hprod : ∀ Q : QL Ω P, ∏ i ∈ Finset.range P,
          Ω.space.phase H (qlab Ω P A i (a, (some Q, false))) = ∏ i, Ω.space.phase H (Q i) := by
        intro Q
        rw [← Fin.prod_univ_eq_prod_range]
        apply Finset.prod_congr rfl; intro i _
        simp [qlab, i.2]
      simp only [hprod, hφ, if_true, Option.elim_some]
      rw [hψexp H a, hkr]
      push_cast
      simp only [nQ, Finset.mul_sum, div_eq_mul_inv]
      apply Finset.sum_congr rfl; intro Q _; ring
    · exact mul_zero _
  have hpp : (offOf Ω P A a0 Rp).postProb = kr ^ 2 := by
    show ∑ H, ∑ a, ∑ z : Option (QL Ω P),
      Complex.normSq ((offOf Ω P A a0 Rp).state (H, (a, (z, false)))) = kr ^ 2
    simp only [hstate]
    have : ∀ (H : Ω.space.F) (a : A), ∑ z : Option (QL Ω P),
        Complex.normSq (if z = none then (kr : ℂ) * ψ (H, a) else 0) =
        kr ^ 2 * Complex.normSq (ψ (H, a)) := by
      intro H a
      rw [Fintype.sum_option]
      simp [Complex.normSq_mul, Complex.normSq_ofReal, sq]
    simp only [this, ← Finset.mul_sum]
    have h1 : ∑ H, ∑ a, Complex.normSq (ψ (H, a)) = 1 := by
      rw [← hψ1, normSq_prod']; rfl
    rw [h1, mul_one]
  refine ⟨by rw [hpp]; positivity, ?_⟩
  funext p
  obtain ⟨⟨H, a⟩, ⟨z, b⟩⟩ := p
  show (if b = false then (offOf Ω P A a0 Rp).state (H, (a, (z, b))) /
    ((Real.sqrt (offOf Ω P A a0 Rp).postProb : ℝ) : ℂ) else 0) = _
  rw [hpp, Real.sqrt_sq hkr_pos.le]
  cases b with
  | true => simp
  | false =>
    rw [show (offOf Ω P A a0 Rp).state (H, a, z, false) = _ from hstate H a z]
    have hkc : (kr : ℂ) ≠ 0 := by exact_mod_cast hkr_pos.ne'
    have hz0 : (offOf Ω P A a0 Rp).z0 = none := rfl
    cases z with
    | none =>
      simp only [hz0, if_true]
      rw [mul_div_cancel_left₀ _ hkc]
    | some Q =>
      simp only [hz0]
      simp only [if_true, Option.some_ne_none, if_false, zero_div]
      split_ifs with h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · rfl

end T4b

end CX

namespace CX

lemma purOp_isHermitian {Ω : BaseModel} (G : Game Ω.space) (hG : G.WF) {T : ℕ} {A : Type}
    [Fintype A] [DecidableEq A] (alg : OnlineAlg G.Pub T A) (halg : alg.WF) :
    (purOp G alg).IsHermitian := by
  have hE := fun H => ((theorem_3_3 Ω.space G hG T A alg halg).1 H).1
  ext r c
  simp only [conjTranspose_apply, purOp]
  by_cases h : r.1 = c.1
  · rw [if_pos h.symm, if_pos h, h]
    have := congrFun (congrFun (hE c.1).eq r.2) c.2
    rw [conjTranspose_apply] at this
    exact this
  · rw [if_neg (fun h' => h h'.symm), if_neg h, star_zero]

lemma projImage_InL (Ω : BaseModel) (P : ℕ) {A : Type} [Fintype A] [DecidableEq A]
    (w : Ω.space.F × A → ℂ) : InL Ω P (tensorId A (Ω.projLe P) *ᵥ w) := by
  intro a
  have : (toLp 2 (fun H => (tensorId A (Ω.projLe P) *ᵥ w) (H, a)) : EuclideanSpace ℂ Ω.space.F) =
      (Ω.L P).starProjection (toLp 2 (fun H => w (H, a))) := by
    ext H
    rw [PiLp.toLp_apply, tensorId_mulVec_apply, BaseModel.projLe, projMat_mulVec]
  rw [this]
  exact Submodule.starProjection_apply_mem _ _

theorem per_alg (Ω : BaseModel) (G : Game Ω.space) (hG : G.WF) (P T : ℕ) (A : Type)
    [Fintype A] [DecidableEq A] (alg : OnlineAlg G.Pub T A) (halg : alg.WF) :
    sizeNorm (Ω.projLe P) (purOp G alg) =
      sSup {x | ∃ off : Offline Ω.space A P, off.WF ∧ 0 < off.postProb ∧
        x = advOf G.kind (winBF G alg off)} := by
  set Sset := {x | ∃ off : Offline Ω.space A P, off.WF ∧ 0 < off.postProb ∧
        x = advOf G.kind (winBF G alg off)} with hSset
  have h33 := theorem_3_3 Ω.space G hG T A alg halg
  have hub : ∀ x ∈ Sset, x ≤ sizeNorm (Ω.projLe P) (purOp G alg) := by
    rintro x ⟨off, hoff, hpp, rfl⟩
    exact bf_le_sizeNorm G hG alg halg off hoff hpp
  have hbdd : BddAbove Sset := ⟨_, hub⟩
  rcases isEmpty_or_nonempty A with hA | hA
  · have h1 : sizeNorm (Ω.projLe P) (purOp G alg) = 0 := by
      apply le_antisymm _ (opNorm_nonneg' _)
      apply opNorm_le_of _ 0 le_rfl
      intro v; simp [normSq]
    have h2 : Sset = ∅ := by
      ext x; simp only [hSset, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨off, -⟩; exact hA.elim off.a0
    rw [h1, h2, Real.sSup_empty]
  · obtain ⟨a0⟩ := hA
    have : Nonempty (Ω.space.F × A) := ⟨(Classical.arbitrary _, a0)⟩
    -- an element of `Sset` from the uniform state
    obtain ⟨off0, hoff0, hpp0, -⟩ := construct (P := P) a0 (v0 Ω.space.F A a0)
      (normSq_v0 _ _ a0) ((v0_InL Ω a0).mono (Nat.zero_le _))
    have hx0 : advOf G.kind (winBF G alg off0) ∈ Sset := ⟨off0, hoff0, hpp0, rfl⟩
    have hne : Sset.Nonempty := ⟨_, hx0⟩
    have hnonneg : ∀ x ∈ Sset, 0 ≤ x := by
      rintro x ⟨off, hoff, hpp, rfl⟩
      rw [h33.2.2.2 P off hoff hpp]; exact norm_nonneg _
    set Pi := tensorId A (Ω.projLe P) with hPi
    set Y := Pi * purOp G alg * Pi with hY
    have hPiH : Pi.IsHermitian := tensorId_projLe_isHermitian Ω P A
    have hYH : Y.IsHermitian := by
      unfold Matrix.IsHermitian
      rw [hY, conjTranspose_mul, conjTranspose_mul, hPiH.eq, (purOp_isHermitian G hG alg halg).eq,
        Matrix.mul_assoc]
    obtain ⟨ψ, l, hψ1, hYψ, hle⟩ := exists_top_eig Y hYH
    apply le_antisymm _ (csSup_le hne hub)
    by_cases hl : l = 0
    · have h0 : sizeNorm (Ω.projLe P) (purOp G alg) ≤ 0 := by
        have : opNorm Y ≤ 0 := by rw [hl, abs_zero] at hle; exact hle
        exact this
      exact h0.trans ((hnonneg _ hx0).trans (le_csSup hbdd hx0))
    · have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast hl
      have hψeq : ψ = (l : ℂ)⁻¹ • (Pi *ᵥ (purOp G alg *ᵥ (Pi *ᵥ ψ))) := by
        rw [mulVec_mulVec, mulVec_mulVec, ← hY, hYψ, smul_smul,
          inv_mul_cancel₀ hlc, one_smul]
      have hψL : InL Ω P ψ := by
        have h1 := projImage_InL Ω P (purOp G alg *ᵥ (Pi *ᵥ ψ))
        have h2 : InL Ω P ((l : ℂ)⁻¹ • (Pi *ᵥ (purOp G alg *ᵥ (Pi *ᵥ ψ)))) := by
          intro a
          have : (toLp 2 (fun H => ((l : ℂ)⁻¹ • (Pi *ᵥ (purOp G alg *ᵥ (Pi *ᵥ ψ)))) (H, a)) :
              EuclideanSpace ℂ Ω.space.F) =
              (l : ℂ)⁻¹ • toLp 2 (fun H => (Pi *ᵥ (purOp G alg *ᵥ (Pi *ᵥ ψ))) (H, a)) := by
            ext H; simp
          rw [this]; exact Submodule.smul_mem _ _ (h1 a)
        rw [hψeq]; exact h2
      have hPiψ : Pi *ᵥ ψ = ψ := (inL_iff _ _ _).mpr hψL
      obtain ⟨off, hoff, hpp, hpost⟩ := construct a0 ψ hψ1 hψL
      have hx : advOf G.kind (winBF G alg off) ∈ Sset := ⟨off, hoff, hpp, rfl⟩
      have hval : advOf G.kind (winBF G alg off) = |l| := by
        rw [h33.2.2.2 P off hoff hpp, hpost, expect_embed,
          ← expect_sandwich Pi (purOp G alg) hPiH ψ hPiψ]
        unfold expect
        rw [← hY, hYψ, dotProduct_smul, ← normSq_cast_eq, hψ1]
        simp
      calc sizeNorm (Ω.projLe P) (purOp G alg) ≤ |l| := hle
        _ = advOf G.kind (winBF G alg off) := hval.symm
        _ ≤ sSup Sset := le_csSup hbdd hx

end CX

open CX in
/-- Theorem 3.5 (arXiv:2609.37467v1, p. 16). -/
theorem solution (Ω : BaseModel) (G : Game Ω.space) (hG : G.WF) (P T : ℕ) :
    advBF G P T = opSup Ω G P T ∧
    ∀ (A : Type) [Fintype A] [DecidableEq A] (alg : OnlineAlg G.Pub T A), alg.WF →
      sizeNorm (Ω.projLe P) (purOp G alg) =
        sSup {x | ∃ off : Offline Ω.space A P, off.WF ∧ 0 < off.postProb ∧
          x = advOf G.kind (winBF G alg off)} := by
  have hnn : 0 ≤ advBF G P T := by
    apply Real.sSup_nonneg
    rintro x ⟨A, iF, iD, alg, off, halg, hoff, hpp, rfl⟩
    rw [(theorem_3_3 Ω.space G hG T A alg halg).2.2.2 P off hoff hpp]
    exact norm_nonneg _
  have hbdd : BddAbove {x | ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A)
      (alg : OnlineAlg G.Pub T A) (off : Offline Ω.space A P), alg.WF ∧ off.WF ∧
        0 < off.postProb ∧ x = advOf G.kind (winBF G alg off)} := by
    refine ⟨1, ?_⟩
    rintro x ⟨A, iF, iD, alg, off, halg, hoff, hpp, rfl⟩
    exact (bf_le_sizeNorm G hG alg halg off hoff hpp).trans (sizeNorm_le_one G alg hG halg P)
  refine ⟨?_, fun A _ _ alg halg => per_alg Ω G hG P T A alg halg⟩
  apply le_antisymm
  · apply Real.sSup_le _ (opSup_nonneg Ω G P T)
    rintro x ⟨A, iF, iD, alg, off, halg, hoff, hpp, rfl⟩
    exact (bf_le_sizeNorm G hG alg halg off hoff hpp).trans (le_opSup Ω G hG P T alg halg)
  · apply Real.sSup_le _ hnn
    rintro x ⟨A, iF, iD, alg, halg, rfl⟩
    rw [per_alg Ω G hG P T A alg halg]
    apply Real.sSup_le _ hnn
    rintro y ⟨off, hoff, hpp, rfl⟩
    exact le_csSup hbdd ⟨A, iF, iD, alg, off, halg, hoff, hpp, rfl⟩
