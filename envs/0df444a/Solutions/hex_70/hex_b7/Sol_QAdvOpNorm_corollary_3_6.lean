-- Prove2me | solution 1 for QAdvOpNorm.corollary_3_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:28:59.615084+00:00
-- url     : https://prove2.me/submissions/75bc0960-eb8f-42f1-ae62-4dbe2ebc3184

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

lemma core_pos (Ω : BaseModel) (G : Game Ω.space) (hG : G.WF) (S T : ℕ) (hS : 1 ≤ S)
    (alg : OnlineAlg G.Pub T (Fin S → Bool)) (halg : alg.WF)
    (ρ : Ω.space.F → Matrix (Fin S → Bool) (Fin S → Bool) ℂ) (hρ : ∀ H, IsDensity (ρ H)) :
    ‖(1 / (Fintype.card Ω.space.F : ℂ)) * ∑ H, trace (ρ H * gameOp G alg H)‖ ≤
      Real.sqrt 2 * sizeNorm (Ω.projLe (S * G.r T)) (purOp G alg) := by
  have hn : (0 : ℝ) < (Fintype.card Ω.space.F : ℝ) := by exact_mod_cast Fintype.card_pos
  have h33 := theorem_3_3 Ω.space G hG T (Fin S → Bool) alg halg
  have hE : ∀ H, (gameOp G alg H).IsHermitian := fun H => (h33.1 H).1
  set β := sizeNorm (Ω.projLe (S * G.r T)) (purOp G alg) with hβdef
  have hβ : 0 ≤ β := opNorm_nonneg' _
  set PP := tensorId (Fin S → Bool) (Ω.projLe (S * G.r T)) with hPi
  have hstep : ∀ j, j < S → ∀ a : Fin S → Bool,
      ‖(toLp 2 (vk G alg a (j+1)) : EuclideanSpace ℂ (Ω.space.F × (Fin S → Bool)))‖ ≤
        β * ‖(toLp 2 (vk G alg a j) : EuclideanSpace ℂ (Ω.space.F × (Fin S → Bool)))‖ := by
    intro j hj a
    have h1 : PP *ᵥ vk G alg a j = vk G alg a j :=
      (inL_iff _ _ _).mpr ((vk_InL G alg a j).mono (Nat.mul_le_mul_right _ hj.le))
    have h2 : PP *ᵥ vk G alg a (j+1) = vk G alg a (j+1) :=
      (inL_iff _ _ _).mpr ((vk_InL G alg a (j+1)).mono (Nat.mul_le_mul_right _ hj))
    have h3 : vk G alg a (j+1) = (PP * purOp G alg * PP) *ᵥ vk G alg a j := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, h1]
      exact h2.symm
    rw [h3]
    exact norm_mulVec_le _ _
  have hpow : ∀ j, j ≤ S → ∀ a : Fin S → Bool,
      ‖(toLp 2 (vk G alg a j) : EuclideanSpace ℂ (Ω.space.F × (Fin S → Bool)))‖ ≤ β ^ j := by
    intro j
    induction j with
    | zero =>
      intro _ a
      have h := normSq_v0 Ω.space.F (Fin S → Bool) a
      rw [normSq_eq_norm_sq] at h
      have hnn := norm_nonneg (toLp 2 (v0 Ω.space.F (Fin S → Bool) a) :
        EuclideanSpace ℂ (Ω.space.F × (Fin S → Bool)))
      show ‖(toLp 2 (v0 Ω.space.F (Fin S → Bool) a) :
        EuclideanSpace ℂ (Ω.space.F × (Fin S → Bool)))‖ ≤ β ^ 0
      rw [pow_zero]; nlinarith
    | succ j ih =>
      intro hj a
      calc _ ≤ β * _ := hstep j (by omega) a
        _ ≤ β * β ^ j := mul_le_mul_of_nonneg_left (ih (by omega) a) hβ
        _ = β ^ (j+1) := by ring
  have hmom : ∀ a : Fin S → Bool, normSq (vk G alg a S) ≤ β ^ (2 * S) := by
    intro a
    rw [normSq_eq_norm_sq, pow_mul']
    exact pow_le_pow_left₀ (norm_nonneg _) (hpow S le_rfl a) 2
  have hsum : (1 / (Fintype.card Ω.space.F : ℝ)) *
      ∑ H, (trace ((gameOp G alg H) ^ (2 * S))).re ≤
      (Fintype.card (Fin S → Bool) : ℝ) * β ^ (2 * S) := by
    have : (1 / (Fintype.card Ω.space.F : ℝ)) * ∑ H, (trace ((gameOp G alg H) ^ (2 * S))).re =
        ∑ a, normSq (vk G alg a S) := by
      simp only [normSq_vk G alg hE]
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl; intro H _
      simp [Matrix.trace, Complex.re_sum]
    rw [this]
    calc ∑ a, normSq (vk G alg a S) ≤ ∑ _a : Fin S → Bool, β ^ (2 * S) :=
          Finset.sum_le_sum fun a _ => hmom a
      _ = _ := by simp
  have hcardA : (Fintype.card (Fin S → Bool) : ℝ) = 2 ^ S := by simp
  set m := (1 / (Fintype.card Ω.space.F : ℝ)) * ∑ H, ‖trace (ρ H * gameOp G alg H)‖
    with hm_def
  have hx : ‖(1 / (Fintype.card Ω.space.F : ℂ)) * ∑ H, trace (ρ H * gameOp G alg H)‖ ≤ m := by
    rw [norm_mul, hm_def]
    have : ‖(1 / (Fintype.card Ω.space.F : ℂ))‖ = 1 / (Fintype.card Ω.space.F : ℝ) := by
      rw [norm_div, norm_one, Complex.norm_natCast]
    rw [this]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  have hm0 : 0 ≤ m := by positivity
  have hw : ∑ _H : Ω.space.F, (1 / (Fintype.card Ω.space.F : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  have hm : m ^ (2 * S) ≤ (2 * β ^ 2) ^ S := by
    calc m ^ (2 * S) = (∑ H, (1 / (Fintype.card Ω.space.F : ℝ)) *
          ‖trace (ρ H * gameOp G alg H)‖) ^ (2 * S) := by rw [hm_def, Finset.mul_sum]
      _ ≤ ∑ H, (1 / (Fintype.card Ω.space.F : ℝ)) * ‖trace (ρ H * gameOp G alg H)‖ ^ (2 * S) :=
          Real.pow_arith_mean_le_arith_mean_pow _ _ _ (fun _ _ => by positivity) hw
            (fun _ _ => norm_nonneg _) _
      _ ≤ ∑ H, (1 / (Fintype.card Ω.space.F : ℝ)) *
            (trace ((gameOp G alg H) ^ (2 * S))).re := by
          apply Finset.sum_le_sum; intro H _
          exact mul_le_mul_of_nonneg_left (trace_density_mul_pow_le _ _ (hρ H) (hE H) S)
            (by positivity)
      _ = (1 / (Fintype.card Ω.space.F : ℝ)) *
            ∑ H, (trace ((gameOp G alg H) ^ (2 * S))).re := by rw [Finset.mul_sum]
      _ ≤ (Fintype.card (Fin S → Bool) : ℝ) * β ^ (2 * S) := hsum
      _ = (2 * β ^ 2) ^ S := by rw [hcardA, mul_pow, ← pow_mul]
  have hm2 : m ^ 2 ≤ 2 * β ^ 2 := by
    rw [pow_mul] at hm
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : S ≠ 0)).mp hm
  have hmle : m ≤ Real.sqrt 2 * β := by
    rw [← Real.sqrt_sq hm0, ← Real.sqrt_sq hβ, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hm2
  exact hx.trans hmle

lemma core_zero (Ω : BaseModel) (G : Game Ω.space) (hG : G.WF) (T : ℕ)
    (alg : OnlineAlg G.Pub T (Fin 0 → Bool)) (halg : alg.WF)
    (ρ : Ω.space.F → Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) (hρ : ∀ H, IsDensity (ρ H)) :
    ‖(1 / (Fintype.card Ω.space.F : ℂ)) * ∑ H, trace (ρ H * gameOp G alg H)‖ ≤
      Real.sqrt 2 * sizeNorm (Ω.projLe 0) (purOp G alg) := by
  set a0 : Fin 0 → Bool := fun i => i.elim0
  have huniq : ∀ b : Fin 0 → Bool, b = a0 := fun b => funext fun i => i.elim0
  set c : ℂ := ((Real.sqrt (Fintype.card Ω.space.F : ℝ))⁻¹ : ℂ) with hc
  set PP := tensorId (Fin 0 → Bool) (Ω.projLe 0)
  have hv : PP *ᵥ v0 Ω.space.F (Fin 0 → Bool) a0 = v0 Ω.space.F (Fin 0 → Bool) a0 :=
    (inL_iff _ _ _).mpr (v0_InL Ω a0)
  have hsum1 : ∀ f : (Fin 0 → Bool) → ℂ, ∑ b, f b = f a0 := by
    intro f
    rw [Fintype.sum_unique]; congr 1
  have htr : ∀ H, trace (ρ H * gameOp G alg H) = gameOp G alg H a0 a0 := by
    intro H
    have h1 : ρ H a0 a0 = 1 := by
      have := (hρ H).2
      rw [Matrix.trace, hsum1] at this
      exact this
    rw [Matrix.trace, hsum1, diag_apply, Matrix.mul_apply, hsum1, h1, one_mul]
  have hcc : star c * c = (1 / (Fintype.card Ω.space.F : ℂ)) := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, hc, normSq_unifc]
    push_cast; ring
  have hexp : expect (purOp G alg) (v0 Ω.space.F (Fin 0 → Bool) a0) =
      (1 / (Fintype.card Ω.space.F : ℂ)) * ∑ H, trace (ρ H * gameOp G alg H) := by
    have hM : purOp G alg *ᵥ v0 Ω.space.F (Fin 0 → Bool) a0 = vk G alg a0 1 := rfl
    unfold expect
    rw [hM, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro H _
    rw [hsum1, Pi.star_apply, vk_apply, htr H, pow_one]
    simp only [v0, if_true]
    rw [← mul_assoc, hcc]
  have hβ0 : 0 ≤ sizeNorm (Ω.projLe 0) (purOp G alg) := opNorm_nonneg' _
  have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 by norm_num)
    rwa [Real.sqrt_one] at this
  rw [← hexp, ← expect_sandwich PP (purOp G alg) (tensorId_projLe_isHermitian Ω 0 _) _ hv]
  calc ‖expect (PP * purOp G alg * PP) (v0 Ω.space.F (Fin 0 → Bool) a0)‖
      ≤ opNorm (PP * purOp G alg * PP) * normSq (v0 Ω.space.F (Fin 0 → Bool) a0) :=
        expect_norm_le _ _
    _ = sizeNorm (Ω.projLe 0) (purOp G alg) := by rw [normSq_v0, mul_one]; rfl
    _ ≤ Real.sqrt 2 * sizeNorm (Ω.projLe 0) (purOp G alg) := by nlinarith

end CX

/-- Corollary 3.6 (QAI security from database-size-restricted operator bounds;
arXiv:2609.37467v1, p. 19). -/
theorem solution (Ω : BaseModel) (G : Game Ω.space) (hG : G.WF) (S T : ℕ) :
    advQAI G S T ≤ Real.sqrt 2 * opSup Ω G (2 * S * (G.TS + T + G.TV)) T := by
  have hP : 2 * S * (G.TS + T + G.TV) = S * G.r T := by simp only [Game.r]; ring
  apply Real.sSup_le
  · rintro x ⟨alg, halg, ρ, hρ, rfl⟩
    rw [(theorem_3_3 Ω.space G hG T _ alg halg).2.2.1 ρ hρ]
    rcases Nat.eq_zero_or_pos S with hS | hS
    · subst hS
      have h1 := CX.core_zero Ω G hG T alg halg ρ hρ
      have h2 := CX.le_opSup Ω G hG 0 T alg halg
      simp only [mul_zero, zero_mul]
      calc _ ≤ _ := h1
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    · have h1 := CX.core_pos Ω G hG S T hS alg halg ρ hρ
      have h2 := CX.le_opSup Ω G hG (S * G.r T) T alg halg
      rw [hP]
      calc _ ≤ _ := h1
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  · exact mul_nonneg (Real.sqrt_nonneg _) (CX.opSup_nonneg Ω G _ T)
