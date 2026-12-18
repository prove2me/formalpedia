-- Prove2me | solution 1 for QAdvOpNorm.theorem_4_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:25:53.564091+00:00
-- url     : https://prove2.me/submissions/1014ba38-d5a3-4831-b2d5-0e86471de57f

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
import Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle
import Definitions.hex_24.hex_87.Def_QAdvOpNorm_Game
import Theorems.hex_34.hex_d2.Thm_QAdvOpNorm_fact_2_2
import Theorems.hex_6b.hex_9c.Thm_QAdvOpNorm_fact_2_4
import Theorems.hex_7d.hex_fa.Thm_QAdvOpNorm_theorem_3_3
import Theorems.hex_e2.hex_c4.Thm_QAdvOpNorm_corollary_3_6_salted
import Theorems.hex_2a.hex_70.Thm_QAdvOpNorm_lemma_4_3

set_option autoImplicit false

open Matrix WithLp
open scoped ComplexOrder

open QAdvOpNorm
namespace CY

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

/-- an abstract database hierarchy: monotone, and a phase query raises it by one -/
structure Hier (Ωs : OracleSpace) where
  L : ℕ → Submodule ℂ (EuclideanSpace ℂ Ωs.F)
  mono : ∀ {P Q : ℕ}, P ≤ Q → L P ≤ L Q
  phase : ∀ (q : Ωs.X × Fin Ωs.m) (P : ℕ) (f : EuclideanSpace ℂ Ωs.F), f ∈ L P →
    (toLp 2 (fun H => Ωs.phase H q * ofLp f H) : EuclideanSpace ℂ Ωs.F) ∈ L (P + 1)

variable {Ωs : OracleSpace} (hh : Hier Ωs)

def InH (P : ℕ) {Z : Type} (v : Ωs.F × Z → ℂ) : Prop :=
  ∀ z, (toLp 2 fun H => v (H, z)) ∈ hh.L P

lemma inH_iff (P : ℕ) {Z : Type} [Fintype Z] [DecidableEq Z] (v : Ωs.F × Z → ℂ) :
    tensorId Z (projMat (hh.L P)) *ᵥ v = v ↔ InH hh P v := by
  constructor
  · intro h z
    have hz : projMat (hh.L P) *ᵥ (fun H => v (H, z)) = fun H => v (H, z) := by
      funext H
      have := congrFun h (H, z)
      rw [tensorId_mulVec_apply] at this
      exact this
    rw [projMat_mulVec] at hz
    rw [← Submodule.starProjection_eq_self_iff]
    apply_fun toLp 2 at hz
    simpa using hz
  · intro h
    funext p
    rw [tensorId_mulVec_apply, projMat_mulVec, Submodule.starProjection_eq_self_iff.mpr (h p.2)]

variable {hh}

lemma InH.mono {P Q : ℕ} {Z : Type} {v : Ωs.F × Z → ℂ} (hv : InH hh P v) (h : P ≤ Q) :
    InH hh Q v := fun z => hh.mono h (hv z)

variable (hh)

def act {F Z1 Z2 : Type} [Fintype Z2] (X : F → Matrix Z1 Z2 ℂ) (v : F × Z2 → ℂ) :
    F × Z1 → ℂ :=
  fun p => ∑ z, X p.1 p.2 z * v (p.1, z)

def RaiseH (k : ℕ) {Z1 Z2 : Type} [Fintype Z2] (X : Ωs.F → Matrix Z1 Z2 ℂ) : Prop :=
  ∀ P (v : Ωs.F × Z2 → ℂ), InH hh P v → InH hh (P + k) (act X v)

variable {hh}

lemma RaiseH.mono {k k' : ℕ} {Z1 Z2 : Type} [Fintype Z2] {X : Ωs.F → Matrix Z1 Z2 ℂ}
    (hX : RaiseH hh k X) (h : k ≤ k') : RaiseH hh k' X :=
  fun P v hv => (hX P v hv).mono (by omega)

lemma act_mul {F Z1 Z2 Z3 : Type} [Fintype Z2] [Fintype Z3]
    (X : F → Matrix Z1 Z2 ℂ) (Y : F → Matrix Z2 Z3 ℂ) (v : F × Z3 → ℂ) :
    act (fun H => X H * Y H) v = act X (act Y v) := by
  funext p
  simp only [act, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro z _; apply Finset.sum_congr rfl; intro y _; ring

lemma RaiseH.mul {a b : ℕ} {Z1 Z2 Z3 : Type} [Fintype Z2] [Fintype Z3]
    {X : Ωs.F → Matrix Z1 Z2 ℂ} {Y : Ωs.F → Matrix Z2 Z3 ℂ}
    (hX : RaiseH hh a X) (hY : RaiseH hh b Y) : RaiseH hh (a + b) (fun H => X H * Y H) := by
  intro P v hv
  rw [act_mul]
  have := hX _ _ (hY P v hv)
  rwa [show P + b + a = P + (a + b) by omega] at this

lemma toLp_sum_smul {F Z : Type} [Fintype F] [Fintype Z] (c : Z → ℂ) (f : Z → F → ℂ) :
    (toLp 2 (fun H => ∑ z, c z * f z H) : EuclideanSpace ℂ F) =
      ∑ z, c z • (toLp 2 (f z) : EuclideanSpace ℂ F) := by
  ext H
  simp [Finset.sum_apply]

lemma inH_sum_smul {P : ℕ} {Z1 Z2 : Type} [Fintype Z2]
    (c : Z1 → Z2 → ℂ) (v : Ωs.F × Z2 → ℂ) (hv : InH hh P v) :
    InH hh P (fun p : Ωs.F × Z1 => ∑ z, c p.2 z * v (p.1, z)) := by
  intro z1
  rw [toLp_sum_smul (fun z => c z1 z) (fun z H => v (H, z))]
  exact Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (hv z)

lemma inH_lin {P : ℕ} {Z : Type} (c d : ℂ) (v w : Ωs.F × Z → ℂ)
    (hv : InH hh P v) (hw : InH hh P w) : InH hh P (fun p => c * v p + d * w p) := by
  intro z
  have : (toLp 2 fun H => c * v (H, z) + d * w (H, z) : EuclideanSpace ℂ Ωs.F) =
      c • (toLp 2 fun H => v (H, z)) + d • (toLp 2 fun H => w (H, z)) := by
    ext H; simp
  rw [this]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hv z)) (Submodule.smul_mem _ _ (hw z))

lemma RaiseH.const {Z1 Z2 : Type} [Fintype Z2] (U : Matrix Z1 Z2 ℂ) :
    RaiseH hh 0 (fun _ => U) := by
  intro P v hv
  exact inH_sum_smul (fun z1 z2 => U z1 z2) v hv

lemma act_phaseOp {Z : Type} [Fintype Z] [DecidableEq Z]
    (q : Z → Ωs.X × Fin Ωs.m) (v : Ωs.F × Z → ℂ) (p : Ωs.F × Z) :
    act (fun H => Ωs.phaseOp q H) v p = Ωs.phase p.1 (q p.2) * v p := by
  simp [act, OracleSpace.phaseOp, diagonal_apply]

lemma RaiseH.phase {Z : Type} [Fintype Z] [DecidableEq Z] (q : Z → Ωs.X × Fin Ωs.m) :
    RaiseH hh 1 (fun H => Ωs.phaseOp q H) := by
  intro P v hv z
  have := hh.phase (q z) P _ (hv z)
  simp only [act_phaseOp]
  simpa using this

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

lemma RaiseH.phase_adj {Z : Type} [Fintype Z] [DecidableEq Z] (q : Z → Ωs.X × Fin Ωs.m) :
    RaiseH hh 1 (fun H => (Ωs.phaseOp q H)ᴴ) := by
  have : (fun H => (Ωs.phaseOp q H)ᴴ) =
      fun H => Ωs.phaseOp (fun z => ((q z).1, -(q z).2)) H := by
    funext H; exact phaseOp_conjTranspose q H
  rw [this]
  exact RaiseH.phase _

variable (hh)

def GoodH (k : ℕ) {Z1 Z2 : Type} [Fintype Z1] [Fintype Z2]
    (X : Ωs.F → Matrix Z1 Z2 ℂ) : Prop :=
  RaiseH hh k X ∧ RaiseH hh k (fun H => (X H)ᴴ)

variable {hh}

lemma GoodH.mono {k k' : ℕ} {Z1 Z2 : Type} [Fintype Z1] [Fintype Z2]
    {X : Ωs.F → Matrix Z1 Z2 ℂ} (hX : GoodH hh k X) (h : k ≤ k') : GoodH hh k' X :=
  ⟨hX.1.mono h, hX.2.mono h⟩

lemma GoodH.mul {a b : ℕ} {Z1 Z2 Z3 : Type} [Fintype Z1] [Fintype Z2]
    [Fintype Z3] {X : Ωs.F → Matrix Z1 Z2 ℂ} {Y : Ωs.F → Matrix Z2 Z3 ℂ}
    (hX : GoodH hh a X) (hY : GoodH hh b Y) : GoodH hh (a + b) (fun H => X H * Y H) := by
  refine ⟨hX.1.mul hY.1, ?_⟩
  have := hY.2.mul hX.2
  simp only [conjTranspose_mul]
  exact this.mono (by omega)

lemma GoodH.adj {k : ℕ} {Z1 Z2 : Type} [Fintype Z1] [Fintype Z2]
    {X : Ωs.F → Matrix Z1 Z2 ℂ} (hX : GoodH hh k X) : GoodH hh k (fun H => (X H)ᴴ) := by
  refine ⟨hX.2, ?_⟩
  simp only [conjTranspose_conjTranspose]
  exact hX.1

lemma GoodH.const {Z1 Z2 : Type} [Fintype Z1] [Fintype Z2]
    (U : Matrix Z1 Z2 ℂ) : GoodH hh 0 (fun _ => U) := ⟨RaiseH.const U, RaiseH.const Uᴴ⟩

lemma GoodH.phase {Z : Type} [Fintype Z] [DecidableEq Z]
    (q : Z → Ωs.X × Fin Ωs.m) : GoodH hh 1 (fun H => Ωs.phaseOp q H) :=
  ⟨RaiseH.phase q, RaiseH.phase_adj q⟩

lemma good_runTo {Z : Type} [Fintype Z] [DecidableEq Z] {t : ℕ}
    (c : QCirc Ωs Z t) (k : ℕ) : GoodH hh k (fun H => c.runTo H k) := by
  induction k with
  | zero => exact GoodH.const (c.U 0)
  | succ k ih =>
    have := ((GoodH.const (hh := hh) (c.U (k+1))).mul (GoodH.phase (hh := hh) (c.q k))).mul ih
    exact this.mono (by omega)

end CY

namespace CY

section Lifts

variable {Ωs : OracleSpace} {hh : Hier Ωs} (G : Game Ωs) {T : ℕ} {A : Type} [Fintype A] [DecidableEq A]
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

lemma act_blk (B : Ωs.F → A × alg.W → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ)
    (v : Ωs.F × Full G alg → ℂ) (H : Ωs.F) (a : A) (w : alg.W) (cp : G.C × G.Pub) :
    act (fun H => blk G alg (B H)) v (H, (a, w, cp)) =
      act (fun H => B H (a, w)) (fun q : Ωs.F × (G.C × G.Pub) => v (q.1, (a, w, q.2)))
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

lemma raise_blk {k : ℕ} (B : Ωs.F → A × alg.W → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ)
    (hB : ∀ aw, RaiseH hh k (fun H => B H aw)) : RaiseH hh k (fun H => blk G alg (B H)) := by
  intro P v hv z
  obtain ⟨a, w, cp⟩ := z
  have hsub : InH hh P (fun q : Ωs.F × (G.C × G.Pub) => v (q.1, (a, w, q.2))) :=
    fun cp => hv (a, w, cp)
  have := hB (a, w) P _ hsub cp
  simpa only [act_blk] using this

lemma good_blk {k : ℕ} (B : Ωs.F → A × alg.W → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ)
    (hB : ∀ aw, GoodH hh k (fun H => B H aw)) : GoodH hh k (fun H => blk G alg (B H)) := by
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

lemma good_liftG {k : ℕ} {X : Ωs.F → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ}
    (hX : GoodH hh k X) : GoodH hh k (fun H => QAdvOpNorm.liftG G alg (X H)) :=
  good_blk G alg (fun H _ => X H) (fun _ => hX)

lemma good_liftCtrl {k : ℕ} {X : Ωs.F → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ}
    (hX : GoodH hh k X) (b : A × alg.W → Bool) :
    GoodH hh k (fun H => QAdvOpNorm.liftCtrl G alg (X H) b) := by
  simp only [liftCtrl_eq_blk]
  refine good_blk G alg (fun H aw => if b aw then X H else 1) (fun aw => ?_)
  by_cases hb : b aw = true
  · simp only [hb, if_true]; exact hX
  · simp only [hb]; exact (GoodH.const (hh := hh) (1 : Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ)).mono
      (Nat.zero_le _)

lemma good_advRunTo (k : ℕ) : GoodH hh k (fun H => QAdvOpNorm.advRunTo G alg H k) := by
  induction k with
  | zero => exact GoodH.const _
  | succ k ih =>
    have h1 : GoodH hh 1 (fun H => QAdvOpNorm.liftCtrl G alg (G.iface.run H) (alg.ctrl k)) :=
      good_liftCtrl G alg (good_runTo (hh := hh) G.iface 1) (alg.ctrl k)
    have := ((GoodH.const (hh := hh) (liftA G alg (alg.U (k+1)))).mul h1).mul ih
    exact this.mono (by omega)

lemma good_jointU : GoodH hh (G.TV + alg.t + G.TS) (fun H => QAdvOpNorm.jointU G alg H) := by
  have h1 : GoodH hh G.TV (fun H => QAdvOpNorm.liftG G alg (G.verify.run H)) :=
    good_liftG G alg (good_runTo (hh := hh) G.verify G.TV)
  have h2 := good_advRunTo (hh := hh) G alg alg.t
  have h3 : GoodH hh G.TS (fun H => QAdvOpNorm.liftG G alg (G.sample.run H)) :=
    good_liftG G alg (good_runTo (hh := hh) G.sample G.TS)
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

lemma pulledOp_eq (H : Ωs.F) (Pr : Matrix (Full G alg) (Full G alg) ℂ) :
    pulledOp G alg H Pr =
      (Jmat G alg)ᴴ * ((QAdvOpNorm.jointU G alg H)ᴴ * Pr * QAdvOpNorm.jointU G alg H) *
        Jmat G alg := by
  ext a a'
  rw [pulled_general]
  rfl

lemma raise_pulledOp (Pr : Matrix (Full G alg) (Full G alg) ℂ) :
    RaiseH hh (2 * (G.TS + alg.t + G.TV)) (fun H => pulledOp G alg H Pr) := by
  have hJ := good_jointU (hh := hh) G alg
  have h := (((GoodH.const (hh := hh) (Jmat G alg)ᴴ).mul ((hJ.adj.mul (GoodH.const Pr)).mul hJ)).mul
    (GoodH.const (Jmat G alg))).1
  have heq : (fun H => pulledOp G alg H Pr) = fun H => (Jmat G alg)ᴴ *
      ((QAdvOpNorm.jointU G alg H)ᴴ * Pr * QAdvOpNorm.jointU G alg H) * Jmat G alg := by
    funext H; exact pulledOp_eq G alg H Pr
  rw [heq]
  exact h.mono (by omega)

lemma raise_gameOp : RaiseH hh (2 * (G.TS + alg.t + G.TV)) (fun H => gameOp G alg H) := by
  have h1 := raise_pulledOp (hh := hh) G alg (accProj G alg)
  have h2 := raise_pulledOp (hh := hh) G alg (rejProj G alg)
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
    exact inH_lin _ _ _ _ e1 e2

lemma purOp_mulVec (v : Ωs.F × A → ℂ) :
    purOp G alg *ᵥ v = act (fun H => gameOp G alg H) v := by
  funext p
  simp only [mulVec, dotProduct, purOp, act, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro b _ hb; apply Finset.sum_eq_zero; intro a _; simp [Ne.symm hb]
  · simp

lemma purOp_InL (P : ℕ) (v : Ωs.F × A → ℂ) (hv : InH hh P v) :
    InH hh (P + G.r T) (purOp G alg *ᵥ v) := by
  rw [purOp_mulVec]
  refine (raise_gameOp (hh := hh) G alg P v hv).mono ?_
  have := alg.ht
  simp only [Game.r]; omega

end Lifts

end CY

namespace CY

lemma fix_iff {F : Type} [Fintype F] [DecidableEq F] (K : Submodule ℂ (EuclideanSpace ℂ F))
    {Z : Type} [Fintype Z] [DecidableEq Z] (v : F × Z → ℂ) :
    tensorId Z (projMat K) *ᵥ v = v ↔ ∀ z, (toLp 2 fun H => v (H, z)) ∈ K := by
  constructor
  · intro h z
    have hz : projMat K *ᵥ (fun H => v (H, z)) = fun H => v (H, z) := by
      funext H
      have := congrFun h (H, z)
      rw [tensorId_mulVec_apply] at this
      exact this
    rw [projMat_mulVec] at hz
    rw [← Submodule.starProjection_eq_self_iff]
    apply_fun toLp 2 at hz
    simpa using hz
  · intro h
    funext p
    rw [tensorId_mulVec_apply, projMat_mulVec, Submodule.starProjection_eq_self_iff.mpr (h p.2)]

lemma baseL_mono (Ω : BaseModel) {P Q : ℕ} (h : P ≤ Q) : Ω.L P ≤ Ω.L Q := by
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

lemma baseL_phase (Ω : BaseModel) (q : Ω.space.X × Fin Ω.space.m) (P : ℕ)
    (f : EuclideanSpace ℂ Ω.space.F) (hf : f ∈ Ω.L P) :
    (toLp 2 (fun H => Ω.space.phase H q * ofLp f H) : EuclideanSpace ℂ Ω.space.F) ∈
      Ω.L (P + 1) := by
  set v : Ω.space.F × Unit → ℂ := fun p => ofLp f p.1
  have hv : tensorId Unit (projMat (Ω.L P)) *ᵥ v = v := (fix_iff _ v).mpr (fun _ => by simpa using hf)
  have key : tensorId Unit (projMat (Ω.L (P + 1))) *ᵥ (Ω.space.purPhaseOp (fun _ => q) *ᵥ v) =
      Ω.space.purPhaseOp (fun _ => q) *ᵥ v := by
    cases Ω with
    | qrom N M hN hM => exact fact_2_2 N M hN hM Unit (fun _ => q) P v hv
    | qrpm N hN => exact fact_2_4 N hN Unit (fun _ => q) P v hv
  have := (fix_iff _ _).mp key ()
  simpa [OracleSpace.purPhaseOp, mulVec_diagonal, v] using this

/-- the base database hierarchy -/
noncomputable def baseHier (Ω : BaseModel) : Hier Ω.space where
  L := Ω.L
  mono := baseL_mono Ω
  phase := baseL_phase Ω

/-! ### the salted hierarchy -/

lemma Dexact_le (Ω : BaseModel) (j : ℕ) : Ω.Dexact j ≤ Ω.L j := by
  unfold BaseModel.Dexact
  split_ifs with h
  · subst h; exact le_rfl
  · exact inf_le_left

lemma L_succ_eq (Ω : BaseModel) (m : ℕ) : Ω.L (m + 1) = Ω.L m ⊔ Ω.Dexact (m + 1) := by
  have h := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (baseL_mono Ω (Nat.le_succ m))
  unfold BaseModel.Dexact
  rw [if_neg (Nat.succ_ne_zero m), Nat.add_sub_cancel, inf_comm]
  exact h.symm

lemma prodVec_update_apply {F : Type} [Fintype F] {K : ℕ} [DecidableEq (Fin K)]
    (v : Fin K → EuclideanSpace ℂ F) (s : Fin K) (w : EuclideanSpace ℂ F) (H : Fin K → F) :
    ofLp (prodVec (Function.update v s w)) H =
      ofLp w (H s) * ∏ t ∈ Finset.univ \ {s}, ofLp (v t) (H t) := by
  unfold prodVec
  rw [PiLp.toLp_apply]
  have : (fun t => ofLp (Function.update v s w t) (H t)) =
      Function.update (fun t => ofLp (v t) (H t)) s (ofLp w (H s)) := by
    funext t
    by_cases ht : t = s
    · subst ht; simp
    · simp [Function.update_of_ne ht]
  rw [this, Finset.prod_update_of_mem (Finset.mem_univ s)]

lemma prodVec_update_add {F : Type} [Fintype F] {K : ℕ} (v : Fin K → EuclideanSpace ℂ F)
    (s : Fin K) (a b : EuclideanSpace ℂ F) :
    prodVec (Function.update v s (a + b)) =
      prodVec (Function.update v s a) + prodVec (Function.update v s b) := by
  ext H
  simp only [PiLp.add_apply]
  rw [prodVec_update_apply, prodVec_update_apply, prodVec_update_apply]
  simp [add_mul]

lemma saltedL_mono (Ω : BaseModel) (K : ℕ) {P Q : ℕ} (h : P ≤ Q) :
    saltedL Ω K P ≤ saltedL Ω K Q := by
  apply Submodule.span_mono
  rintro w ⟨j, v, hj, hv, rfl⟩
  exact ⟨j, v, le_trans hj h, hv, rfl⟩

lemma update_mem_saltedL (Ω : BaseModel) (K : ℕ) (j : Fin K → ℕ)
    (v : Fin K → EuclideanSpace ℂ Ω.space.F) (hv : ∀ t, v t ∈ Ω.Dexact (j t)) (s : Fin K) :
    ∀ m (w : EuclideanSpace ℂ Ω.space.F), w ∈ Ω.L m →
      prodVec (Function.update v s w) ∈ saltedL Ω K (∑ t, Function.update j s m t) := by
  intro m
  induction m with
  | zero =>
    intro w hw
    apply Submodule.subset_span
    refine ⟨Function.update j s 0, Function.update v s w, le_rfl, ?_, rfl⟩
    intro t
    by_cases ht : t = s
    · subst ht
      simp only [Function.update_self]
      unfold BaseModel.Dexact; simpa using hw
    · simp only [Function.update_of_ne ht]; exact hv t
  | succ m ih =>
    intro w hw
    rw [L_succ_eq] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hw
    rw [prodVec_update_add]
    refine Submodule.add_mem _ ?_ ?_
    · refine saltedL_mono Ω K ?_ (ih a ha)
      apply Finset.sum_le_sum; intro t _
      by_cases ht : t = s
      · subst ht; simp
      · simp [Function.update_of_ne ht]
    · apply Submodule.subset_span
      refine ⟨Function.update j s (m + 1), Function.update v s b, le_rfl, ?_, rfl⟩
      intro t
      by_cases ht : t = s
      · subst ht; simpa using hb
      · simp only [Function.update_of_ne ht]; exact hv t

lemma sum_update_succ {K : ℕ} (j : Fin K → ℕ) (s : Fin K) :
    ∑ t, Function.update j s (j s + 1) t = ∑ t, j t + 1 := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ s), ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  rw [Finset.sdiff_singleton_eq_erase]
  ring

lemma saltedL_phase (Ω : BaseModel) (K : ℕ)
    (q : (Fin K × Ω.space.X) × Fin Ω.space.m) (P : ℕ)
    (f : EuclideanSpace ℂ (Fin K → Ω.space.F)) (hf : f ∈ saltedL Ω K P) :
    (toLp 2 (fun H : Fin K → Ω.space.F => Ω.space.phase (H q.1.1) (q.1.2, q.2) * ofLp f H) :
      EuclideanSpace ℂ (Fin K → Ω.space.F)) ∈ saltedL Ω K (P + 1) := by
  obtain ⟨⟨s, x⟩, u⟩ := q
  induction hf using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨j, v, hj, hv, rfl⟩ := hw
    set g : EuclideanSpace ℂ Ω.space.F :=
      toLp 2 (fun h => Ω.space.phase h (x, u) * ofLp (v s) h) with hg
    have hgL : g ∈ Ω.L (j s + 1) := baseL_phase Ω (x, u) (j s) (v s) (Dexact_le Ω _ (hv s))
    have h1 := update_mem_saltedL Ω K j v hv s (j s + 1) g hgL
    rw [sum_update_succ] at h1
    have h2 : (toLp 2 (fun H : Fin K → Ω.space.F => Ω.space.phase (H s) (x, u) *
        ofLp (prodVec v) H) : EuclideanSpace ℂ (Fin K → Ω.space.F)) =
        prodVec (Function.update v s g) := by
      ext H
      rw [prodVec_update_apply]
      simp only [PiLp.toLp_apply, hg]
      unfold prodVec
      rw [PiLp.toLp_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s),
        Finset.sdiff_singleton_eq_erase]
      ring
    rw [h2]
    exact saltedL_mono Ω K (by omega) h1
  | zero =>
    have : (toLp 2 (fun H : Fin K → Ω.space.F => Ω.space.phase (H s) (x, u) *
        ofLp (0 : EuclideanSpace ℂ (Fin K → Ω.space.F)) H) :
        EuclideanSpace ℂ (Fin K → Ω.space.F)) = 0 := by ext H; simp
    rw [this]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    have : (toLp 2 (fun H : Fin K → Ω.space.F => Ω.space.phase (H s) (x, u) * ofLp (a + b) H) :
        EuclideanSpace ℂ (Fin K → Ω.space.F)) =
        toLp 2 (fun H => Ω.space.phase (H s) (x, u) * ofLp a H) +
        toLp 2 (fun H => Ω.space.phase (H s) (x, u) * ofLp b H) := by
      ext H; simp [mul_add, Pi.add_apply]
    rw [this]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    have : (toLp 2 (fun H : Fin K → Ω.space.F => Ω.space.phase (H s) (x, u) * ofLp (c • a) H) :
        EuclideanSpace ℂ (Fin K → Ω.space.F)) =
        c • toLp 2 (fun H => Ω.space.phase (H s) (x, u) * ofLp a H) := by
      ext H; simp; ring
    rw [this]; exact Submodule.smul_mem _ _ ha

/-- the salted database hierarchy -/
noncomputable def saltHier (Ω : BaseModel) (K : ℕ) (hK : 0 < K) :
    Hier (saltSpace Ω.space K hK) where
  L := saltedL Ω K
  mono := saltedL_mono Ω K
  phase := fun q P f hf => saltedL_phase Ω K q P f hf

end CY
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

namespace CY

def blkM {S C Q P : Type} [DecidableEq S] [DecidableEq Q]
    (B : S × Q → Matrix (C × P) (C × P) ℂ) : Matrix ((S × C) × (Q × P)) ((S × C) × (Q × P)) ℂ :=
  fun r c => if r.1.1 = c.1.1 ∧ r.2.1 = c.2.1 then B (r.1.1, r.2.1) (r.1.2, r.2.2) (c.1.2, c.2.2)
    else 0

lemma blk_unitary {S C Q P : Type} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
    [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P]
    (B : S × Q → Matrix (C × P) (C × P) ℂ) (hB : ∀ l, B l ∈ unitaryGroup (C × P) ℂ) :
    blkM B ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff']
  ext ⟨⟨s, cb⟩, ⟨q, pb⟩⟩ ⟨⟨s', cb'⟩, ⟨q', pb'⟩⟩
  simp only [mul_apply, star_apply, one_apply, blkM]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_comm, Finset.sum_eq_single q]
    · by_cases h : s = s' ∧ q = q'
      · obtain ⟨rfl, rfl⟩ := h
        have hu := congrFun (congrFun (mem_unitaryGroup_iff'.mp (hB (s, q))) (cb, pb)) (cb', pb')
        simp only [mul_apply, star_apply, one_apply, Fintype.sum_prod_type] at hu
        simp only [and_self, if_true, Prod.mk.injEq, true_and]
        convert hu using 2
        · simp [Prod.ext_iff]
      · simp only [Prod.mk.injEq]
        rw [if_neg (by tauto)]
        apply Finset.sum_eq_zero; intro cb'' _; apply Finset.sum_eq_zero; intro pb'' _
        by_cases h1 : s = s'
        · have h2 : q ≠ q' := fun h2 => h ⟨h1, h2⟩
          simp [h2]
        · simp [h1]
    · intro b _ hb
      apply Finset.sum_eq_zero; intro cb'' _; apply Finset.sum_eq_zero; intro pb'' _
      simp [Ne.symm hb, hb]
    · simp
  · intro b _ hb
    apply Finset.sum_eq_zero; intro cb'' _; apply Finset.sum_eq_zero; intro q'' _
    apply Finset.sum_eq_zero; intro pb'' _
    simp [Ne.symm hb, hb]
  · simp

variable {Ω : OracleSpace} (G : Game Ω) (K : ℕ) (hK : 0 < K)

lemma saltLift_WF {t : ℕ} (c : QCirc Ω (G.C × G.Pub) t) (hc : c.WF) :
    (saltLiftCirc G K hK c).WF := by
  intro i hi
  exact blk_unitary (fun _ => c.U i) (fun _ => hc i hi)

lemma saltIface_WF (hc : G.iface.WF) : (saltIface G K hK).WF := by
  intro i hi
  have := blk_unitary (S := Fin K) (C := G.C) (Q := Fin K × Fin K × (Ω.X × Fin Ω.m)) (P := G.Pub)
    (fun l => if l.2.2.1 = l.1 then G.iface.U i else 1)
    (fun l => by
      by_cases h : l.2.2.1 = l.1
      · simp only [h, if_true]; exact hc i hi
      · simp only [h, if_false]; exact Submonoid.one_mem _)
  have heq : (saltIface G K hK).U i =
      blkM (S := Fin K) (C := G.C) (Q := Fin K × Fin K × (Ω.X × Fin Ω.m)) (P := G.Pub)
        (fun l => if l.2.2.1 = l.1 then G.iface.U i else 1) := by
    ext r c
    simp only [saltIface, blkM]
    by_cases h1 : r.1.1 = c.1.1 ∧ r.2.1 = c.2.1
    · rw [if_pos h1, if_pos h1]
      by_cases h2 : r.2.1.2.1 = r.1.1
      · simp [h2]
      · simp only [h2, if_false, one_apply, Prod.mk.injEq]
    · rw [if_neg h1, if_neg h1]
  show (saltIface G K hK).U i ∈ unitaryGroup _ ℂ
  rw [heq]; exact this

lemma saltedGame_WF (hG : G.WF) : (saltedGame G K hK).WF := by
  obtain ⟨hinit, hs, hi, hv⟩ := hG
  refine ⟨?_, saltLift_WF G K hK _ hs, saltIface_WF G K hK hi, saltLift_WF G K hK _ hv⟩
  unfold IsUnitVec at hinit ⊢
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hw : Complex.normSq (((Real.sqrt K)⁻¹ : ℂ)) = 1 / (K : ℝ) := by
    rw [map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt hKpos.le, one_div]
  show ∑ x : (Fin K × G.C) × SaltPub G K, Complex.normSq (((Real.sqrt K)⁻¹ : ℂ) *
    (if x.2.1.1 = x.1.1 ∧ x.2.1.2.1 = x.1.1 ∧ x.2.1.2.2 = Ω.q0 then 1 else 0) *
    G.init (x.1.2, x.2.2)) = 1
  have key : ∀ x : (Fin K × G.C) × SaltPub G K,
      Complex.normSq (((Real.sqrt K)⁻¹ : ℂ) *
        (if x.2.1.1 = x.1.1 ∧ x.2.1.2.1 = x.1.1 ∧ x.2.1.2.2 = Ω.q0 then 1 else 0) *
        G.init (x.1.2, x.2.2)) =
      1 / (K : ℝ) * ((if x.2.1 = (x.1.1, x.1.1, Ω.q0) then 1 else 0) *
        Complex.normSq (G.init (x.1.2, x.2.2))) := by
    intro x
    obtain ⟨⟨s0, cb⟩, ⟨⟨s1, s2, q⟩, pb⟩⟩ := x
    simp only [Prod.mk.injEq]
    split_ifs <;> simp [hw]
  rw [Finset.sum_congr rfl (fun x _ => key x), ← Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  have inner : ∀ (sc : Fin K × G.C), ∑ y : SaltPub G K,
      (if y.1 = (sc.1, sc.1, Ω.q0) then (1 : ℝ) else 0) * Complex.normSq (G.init (sc.2, y.2)) =
      ∑ pb : G.Pub, Complex.normSq (G.init (sc.2, pb)) := by
    intro sc
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (sc.1, sc.1, Ω.q0)]
    · simp
    · intro b _ hb; apply Finset.sum_eq_zero; intro pb _; simp [hb]
    · simp
  simp only [inner]
  rw [Fintype.sum_prod_type]
  have h2 : ∑ cb : G.C, ∑ pb : G.Pub, Complex.normSq (G.init (cb, pb)) = 1 := by
    rw [← hinit, Fintype.sum_prod_type]
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp

end CY
namespace CY
section SaltId

variable {Ω : OracleSpace} (G : Game Ω) (K : ℕ) (hK : 0 < K) {T : ℕ} {A : Type} [Fintype A]
  [DecidableEq A] (alg : OnlineAlg (SaltPub G K) T A)

/-- salt-preserving matrices on `(Fin K × C) × SaltPub` -/
def SPc (X : Matrix ((Fin K × G.C) × SaltPub G K) ((Fin K × G.C) × SaltPub G K) ℂ) : Prop :=
  ∀ x y, x.1.1 ≠ y.1.1 → X x y = 0

/-- salt-preserving matrices on the joint register -/
def SPf (w : Fin K → ℂ) (X : Matrix (Full (saltedWith G K hK w) alg)
    (Full (saltedWith G K hK w) alg) ℂ) : Prop :=
  ∀ x y, x.2.2.1.1 ≠ y.2.2.1.1 → X x y = 0

variable {G K hK alg}

lemma SPc.mul {X Y : Matrix ((Fin K × G.C) × SaltPub G K) ((Fin K × G.C) × SaltPub G K) ℂ}
    (hX : SPc G K X) (hY : SPc G K Y) : SPc G K (X * Y) := by
  intro x y hxy
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero; intro k _
  by_cases hk : x.1.1 = k.1.1
  · rw [hY k y (by rw [← hk]; exact hxy), mul_zero]
  · rw [hX x k hk, zero_mul]

lemma SPc.diag (d : (Fin K × G.C) × SaltPub G K → ℂ) : SPc G K (diagonal d) := by
  intro x y hxy
  rw [diagonal_apply_ne]
  intro h; exact hxy (by rw [h])

lemma SPc.runTo {t : ℕ} (c : QCirc (saltSpace Ω K hK) ((Fin K × G.C) × SaltPub G K) t)
    (hU : ∀ i, SPc G K (c.U i)) (H : (saltSpace Ω K hK).F) (k : ℕ) : SPc G K (c.runTo H k) := by
  induction k with
  | zero => exact hU 0
  | succ k ih => exact ((hU (k+1)).mul (SPc.diag _)).mul ih

lemma SPc_saltLift {t : ℕ} (c : QCirc Ω (G.C × G.Pub) t) (i : ℕ) :
    SPc G K ((saltLiftCirc G K hK c).U i) := by
  intro x y hxy
  simp only [saltLiftCirc]
  rw [if_neg]; intro h; exact hxy h.1

lemma SPc_saltIface (i : ℕ) : SPc G K ((saltIface G K hK).U i) := by
  intro x y hxy
  simp only [saltIface]
  rw [if_neg]; intro h; exact hxy h.1

variable (w : Fin K → ℂ)

lemma SPf.mul {X Y : Matrix (Full (saltedWith G K hK w) alg) (Full (saltedWith G K hK w) alg) ℂ}
    (hX : SPf G K hK alg w X) (hY : SPf G K hK alg w Y) : SPf G K hK alg w (X * Y) := by
  intro x y hxy
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero; intro k _
  by_cases hk : x.2.2.1.1 = k.2.2.1.1
  · rw [hY k y (by rw [← hk]; exact hxy), mul_zero]
  · rw [hX x k hk, zero_mul]

lemma SPf_liftG (X : Matrix ((Fin K × G.C) × SaltPub G K) ((Fin K × G.C) × SaltPub G K) ℂ)
    (hX : SPc G K X) : SPf G K hK alg w (liftG (saltedWith G K hK w) alg X) := by
  intro x y hxy
  simp only [liftG]
  split_ifs
  · exact hX _ _ hxy
  · rfl

lemma SPf_liftCtrl (X : Matrix ((Fin K × G.C) × SaltPub G K) ((Fin K × G.C) × SaltPub G K) ℂ)
    (hX : SPc G K X) (b : A × alg.W → Bool) :
    SPf G K hK alg w (liftCtrl (saltedWith G K hK w) alg X b) := by
  intro x y hxy
  simp only [liftCtrl]
  split_ifs with h1 h2 h3
  · exact hX _ _ hxy
  · exact absurd (by rw [h3]) hxy
  · rfl
  · rfl

lemma SPf_liftA (Y : Matrix (SaltPub G K × A × alg.W) (SaltPub G K × A × alg.W) ℂ) :
    SPf G K hK alg w (liftA (saltedWith G K hK w) alg Y) := by
  intro x y hxy
  simp only [liftA]
  rw [if_neg]; intro h; exact hxy (by rw [h])

lemma SPf_advRunTo (H : (saltSpace Ω K hK).F) (k : ℕ) :
    SPf G K hK alg w (advRunTo (saltedWith G K hK w) alg H k) := by
  induction k with
  | zero => exact SPf_liftA w _
  | succ k ih =>
    refine ((SPf_liftA w _).mul w (SPf_liftCtrl w _ ?_ _)).mul w ih
    exact SPc.runTo _ (SPc_saltIface) H 1

lemma SPf_jointU (H : (saltSpace Ω K hK).F) :
    SPf G K hK alg w (jointU (saltedWith G K hK w) alg H) := by
  refine ((SPf_liftG w _ ?_).mul w (SPf_advRunTo w H _)).mul w (SPf_liftG w _ ?_)
  · exact SPc.runTo _ (SPc_saltLift _) H _
  · exact SPc.runTo _ (SPc_saltLift _) H _

lemma SPf_conjTranspose {X : Matrix (Full (saltedWith G K hK w) alg)
    (Full (saltedWith G K hK w) alg) ℂ} (hX : SPf G K hK alg w X) : SPf G K hK alg w Xᴴ := by
  intro x y hxy
  rw [conjTranspose_apply, hX y x (Ne.symm hxy), star_zero]

lemma SPf_diag (d : Full (saltedWith G K hK w) alg → ℂ) : SPf G K hK alg w (diagonal d) := by
  intro x y hxy
  rw [diagonal_apply_ne]
  intro h; exact hxy (by rw [h])

lemma SPf_sandwich (H : (saltSpace Ω K hK).F) (d : Full (saltedWith G K hK w) alg → ℂ) :
    SPf G K hK alg w ((jointU (saltedWith G K hK w) alg H)ᴴ * diagonal d *
      jointU (saltedWith G K hK w) alg H) :=
  ((SPf_conjTranspose w (SPf_jointU w H)).mul w (SPf_diag w d)).mul w (SPf_jointU w H)

end SaltId

section SaltId2
variable {Ω : OracleSpace} (G : Game Ω) (K : ℕ) (hK : 0 < K) {T : ℕ} {A : Type} [Fintype A]
  [DecidableEq A] (alg : OnlineAlg (SaltPub G K) T A)

lemma advRunTo_eq (w1 w2 : Fin K → ℂ) (H : (saltSpace Ω K hK).F) (k : ℕ) :
    advRunTo (saltedWith G K hK w1) alg H k = advRunTo (saltedWith G K hK w2) alg H k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [advRunTo]; rw [ih]; rfl

lemma Yentry_eq (w : Fin K → ℂ) (H : (saltSpace Ω K hK).F)
    (d : Full (saltedWith G K hK (fun _ => 1)) alg → ℂ) (x y : Full (saltedWith G K hK (fun _ => 1)) alg) :
    ((jointU (saltedWith G K hK w) alg H)ᴴ *
      diagonal (n := Full (saltedWith G K hK w) alg) d *
      jointU (saltedWith G K hK w) alg H) x y =
    ((jointU (saltedWith G K hK (fun _ => 1)) alg H)ᴴ * diagonal d *
      jointU (saltedWith G K hK (fun _ => 1)) alg H) x y := by
  unfold jointU; rw [advRunTo_eq G K hK alg w (fun _ => 1)]; rfl

omit [Fintype A] [DecidableEq A] in
lemma restInit_w (w : Fin K → ℂ) (r : alg.W × ((Fin K × G.C) × SaltPub G K)) :
    restInit (saltedWith G K hK w) alg r =
      w r.2.1.1 * restInit (saltedWith G K hK (fun _ => 1)) alg r := by
  simp only [restInit, saltedWith]
  split_ifs <;> ring

lemma pulled_w (w : Fin K → ℂ) (H : (saltSpace Ω K hK).F)
    (d : Full (saltedWith G K hK (fun _ => 1)) alg → ℂ) (a a' : A) :
    pulledOp (saltedWith G K hK w) alg H (diagonal d) a a' =
      ∑ r : alg.W × ((Fin K × G.C) × SaltPub G K), ∑ r' : alg.W × ((Fin K × G.C) × SaltPub G K),
        (star (w r.2.1.1) * w r'.2.1.1) *
        (star (restInit (saltedWith G K hK (fun _ => 1)) alg r) *
          ((jointU (saltedWith G K hK (fun _ => 1)) alg H)ᴴ * diagonal d *
            jointU (saltedWith G K hK (fun _ => 1)) alg H) (a, r) (a', r') *
          restInit (saltedWith G K hK (fun _ => 1)) alg r') := by
  unfold pulledOp
  apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro r' _
  rw [restInit_w G K hK alg w r, restInit_w G K hK alg w r', star_mul']
  have key : ∀ z1 z2 : ℂ, z1 = z2 →
      star (w r.2.1.1) * star (restInit (saltedWith G K hK (fun _ => 1)) alg r) * z1 *
        (w r'.2.1.1 * restInit (saltedWith G K hK (fun _ => 1)) alg r') =
      star (w r.2.1.1) * w r'.2.1.1 * (star (restInit (saltedWith G K hK (fun _ => 1)) alg r) *
        z2 * restInit (saltedWith G K hK (fun _ => 1)) alg r') := by
    intro z1 z2 h; rw [h]; ring
  exact key _ _ (Yentry_eq G K hK alg w H d (a, r) (a', r'))

lemma pulledOp_unif (H : (saltSpace Ω K hK).F)
    (d : Full (saltedWith G K hK (fun _ => 1)) alg → ℂ) (a a' : A) :
    pulledOp (saltedGame G K hK) alg H (diagonal d) a a' =
      (1 / (K : ℂ)) * ∑ s, pulledOp (saltedFixed G K hK s) alg H (diagonal d) a a' := by
  have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hY := SPf_sandwich (G := G) (K := K) (hK := hK) (alg := alg) (fun _ => 1) H d
  refine (pulled_w G K hK alg _ H d a a').trans ?_
  have hR : ∀ s, pulledOp (saltedFixed G K hK s) alg H (diagonal d) a a' =
      ∑ r : alg.W × ((Fin K × G.C) × SaltPub G K), ∑ r' : alg.W × ((Fin K × G.C) × SaltPub G K),
        (star ((fun s' => if s' = s then (1 : ℂ) else 0) r.2.1.1) *
          (fun s' => if s' = s then (1 : ℂ) else 0) r'.2.1.1) *
        (star (restInit (saltedWith G K hK (fun _ => 1)) alg r) *
          ((jointU (saltedWith G K hK (fun _ => 1)) alg H)ᴴ * diagonal d *
            jointU (saltedWith G K hK (fun _ => 1)) alg H) (a, r) (a', r') *
          restInit (saltedWith G K hK (fun _ => 1)) alg r') := fun s =>
    pulled_w G K hK alg _ H d a a'
  rw [Finset.sum_congr rfl (fun s _ => hR s)]
  set Z : alg.W × ((Fin K × G.C) × SaltPub G K) → alg.W × ((Fin K × G.C) × SaltPub G K) → ℂ :=
    fun r r' => star (restInit (saltedWith G K hK (fun _ => 1)) alg r) *
      ((jointU (saltedWith G K hK (fun _ => 1)) alg H)ᴴ * diagonal d *
        jointU (saltedWith G K hK (fun _ => 1)) alg H) (a, r) (a', r') *
      restInit (saltedWith G K hK (fun _ => 1)) alg r' with hZ
  have hswap : (1 / (K : ℂ)) * ∑ s : Fin K, ∑ r : alg.W × ((Fin K × G.C) × SaltPub G K),
      ∑ r' : alg.W × ((Fin K × G.C) × SaltPub G K),
        (star ((fun s' => if s' = s then (1 : ℂ) else 0) r.2.1.1) *
          (fun s' => if s' = s then (1 : ℂ) else 0) r'.2.1.1) * Z r r' =
      ∑ r : alg.W × ((Fin K × G.C) × SaltPub G K), ∑ r' : alg.W × ((Fin K × G.C) × SaltPub G K),
        (1 / (K : ℂ)) * ((if r.2.1.1 = r'.2.1.1 then (1 : ℂ) else 0) * Z r r') := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r' _
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    congr 2
    rw [Finset.sum_eq_single r.2.1.1]
    · simp [eq_comm]
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  rw [hswap]
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro r' _
  have hc : star (((Real.sqrt K)⁻¹ : ℂ)) * ((Real.sqrt K)⁻¹ : ℂ) = 1 / (K : ℂ) := by
    rw [show star (((Real.sqrt K)⁻¹ : ℂ)) = ((Real.sqrt K)⁻¹ : ℂ) by simp [Complex.conj_ofReal]]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg K)]
    push_cast; ring
  simp only [hc]
  by_cases hs : r.2.1.1 = r'.2.1.1
  · rw [if_pos hs, one_mul]
  · have h0 : ((jointU (saltedWith G K hK (fun _ => 1)) alg H)ᴴ * diagonal d *
        jointU (saltedWith G K hK (fun _ => 1)) alg H) (a, r) (a', r') = 0 := hY (a, r) (a', r') hs
    rw [if_neg hs, zero_mul, mul_zero]
    simp only [hZ, h0, mul_zero, zero_mul]

lemma gameOp_unif (H : (saltSpace Ω K hK).F) (a a' : A) :
    gameOp (saltedGame G K hK) alg H a a' =
      (1 / (K : ℂ)) * ∑ s, gameOp (saltedFixed G K hK s) alg H a a' := by
  have hacc : pulledOp (saltedGame G K hK) alg H (accProj (saltedGame G K hK) alg) a a' =
      (1 / (K : ℂ)) * ∑ s, pulledOp (saltedFixed G K hK s) alg H
        (accProj (saltedFixed G K hK s) alg) a a' :=
    pulledOp_unif G K hK alg H
      (fun r => if (saltedWith G K hK (fun _ => 1)).win r.2.2 then 1 else 0) a a'
  have hrej : pulledOp (saltedGame G K hK) alg H (rejProj (saltedGame G K hK) alg) a a' =
      (1 / (K : ℂ)) * ∑ s, pulledOp (saltedFixed G K hK s) alg H
        (rejProj (saltedFixed G K hK s) alg) a a' :=
    pulledOp_unif G K hK alg H
      (fun r => if (saltedWith G K hK (fun _ => 1)).win r.2.2 then 0 else 1) a a'
  have hk1 : (saltedGame G K hK).kind = G.kind := rfl
  have hk2 : ∀ s, (saltedFixed G K hK s).kind = G.kind := fun _ => rfl
  rcases hk : G.kind with _ | _
  · simp only [gameOp, hk1, hk2, hk]
    exact hacc
  · simp only [gameOp, hk1, hk2, hk, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    rw [hacc, hrej, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    apply Finset.sum_congr rfl; intro s _; ring

lemma purOp_unif : purOp (saltedGame G K hK) alg = avgSaltOp G K hK alg := by
  ext r c
  unfold avgSaltOp
  rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [purOp]
  split_ifs with h
  · exact gameOp_unif G K hK alg r.1 r.2 c.2
  · simp

end SaltId2
end CY

namespace CY

lemma projMat_isHermitian' {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℂ (EuclideanSpace ℂ ι)) : (projMat K).IsHermitian := by
  have h := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm.map_star' K.starProjection
  rw [(isSelfAdjoint_starProjection K).star_eq] at h
  unfold projMat Matrix.IsHermitian
  rw [← star_eq_conjTranspose]
  exact h.symm

section Lam

variable (Ω : BaseModel)

lemma Dexact_orth {i j : ℕ} (h : i < j) (u v : EuclideanSpace ℂ Ω.space.F)
    (hu : u ∈ Ω.Dexact i) (hv : v ∈ Ω.Dexact j) : inner ℂ u v = 0 := by
  have hv' : v ∈ (Ω.L (j - 1))ᗮ := by
    unfold BaseModel.Dexact at hv
    rw [if_neg (by omega)] at hv
    exact hv.2
  have hu' : u ∈ Ω.L (j - 1) := baseL_mono Ω (by omega) (Dexact_le Ω i hu)
  exact (Submodule.mem_orthogonal _ _).mp hv' u hu'

lemma projEq_on_Dexact {i : ℕ} (v : Ω.space.F → ℂ)
    (hv : (toLp 2 v : EuclideanSpace ℂ Ω.space.F) ∈ Ω.Dexact i) (j : ℕ) :
    Ω.projEq j *ᵥ v = if i = j then v else 0 := by
  rw [BaseModel.projEq, projMat_mulVec]
  split_ifs with h
  · subst h; rw [Submodule.starProjection_eq_self_iff.mpr hv]
  · rw [(Submodule.starProjection_apply_eq_zero_iff _).mpr]
    · rfl
    · rw [Submodule.mem_orthogonal]
      intro u hu
      rcases lt_or_gt_of_ne h with hlt | hgt
      · rw [← inner_conj_symm, Dexact_orth Ω hlt _ _ hv hu, map_zero]
      · exact Dexact_orth Ω hgt u _ hu hv

lemma Lam_on_Dexact {i : ℕ} (v : Ω.space.F → ℂ)
    (hv : (toLp 2 v : EuclideanSpace ℂ Ω.space.F) ∈ Ω.Dexact i) :
    Ω.Lam *ᵥ v = (if i ≤ Ω.dom then (i : ℂ) else 0) • v := by
  have h1 : ∀ j, (Ω.projEq j *ᵥ v) = if i = j then v else 0 := projEq_on_Dexact Ω v hv
  funext H
  have h2 : (Ω.Lam *ᵥ v) H = ∑ j ∈ Finset.range (Ω.dom + 1), (j : ℂ) * (Ω.projEq j *ᵥ v) H := by
    simp only [BaseModel.Lam, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro H' _; ring
  rw [h2]
  simp only [h1]
  simp only [apply_ite (fun w : Ω.space.F → ℂ => w H), Pi.zero_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i ≤ Ω.dom
  · rw [if_pos (by omega), if_pos hi]
  · rw [if_neg (by omega), if_neg hi, zero_mul]

lemma Lam_isHermitian : Ω.Lam.IsHermitian := by
  unfold BaseModel.Lam Matrix.IsHermitian
  rw [conjTranspose_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [conjTranspose_smul, BaseModel.projEq, (projMat_isHermitian' _).eq]
  simp

end Lam

lemma sum_agree {F : Type} [Fintype F] [DecidableEq F] {K : ℕ} (s : Fin K) (H : Fin K → F)
    (g : (Fin K → F) → ℂ) :
    ∑ H', (if ∀ t, t ≠ s → H t = H' t then g H' else 0) = ∑ h, g (Function.update H s h) := by
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun H' => H' s) (fun h => Function.update H s h)
  · intros; exact Finset.mem_univ _
  · intro h _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro t ht; rw [Function.update_of_ne ht]
  · intro H' hH'
    have hH'' : ∀ t, t ≠ s → H t = H' t := by simpa using hH'
    funext t
    by_cases ht : t = s
    · subst ht; simp
    · rw [Function.update_of_ne ht]; exact hH'' t ht
  · intro h _; simp
  · intro H' hH'
    have hH'' : ∀ t, t ≠ s → H t = H' t := by simpa using hH'
    congr 1
    funext t
    by_cases ht : t = s
    · subst ht; simp
    · rw [Function.update_of_ne ht]; exact (hH'' t ht).symm

lemma prodVec_apply_update {F : Type} [Fintype F] [DecidableEq F] {K : ℕ}
    (v : Fin K → EuclideanSpace ℂ F) (s : Fin K) (H : Fin K → F) (h : F) :
    ofLp (prodVec v) (Function.update H s h) =
      ofLp (v s) h * ∏ t ∈ Finset.univ \ {s}, ofLp (v t) (H t) := by
  unfold prodVec
  rw [PiLp.toLp_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s),
    Finset.sdiff_singleton_eq_erase, Function.update_self]
  congr 1
  apply Finset.prod_congr rfl; intro t ht
  rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]

lemma localOp_prodVec {F : Type} [Fintype F] [DecidableEq F] {K : ℕ} (X : Matrix F F ℂ)
    (s : Fin K) (v : Fin K → EuclideanSpace ℂ F) :
    localOp X s *ᵥ ofLp (prodVec v) =
      ofLp (prodVec (Function.update v s (toLp 2 (X *ᵥ ofLp (v s))))) := by
  funext H
  rw [prodVec_update_apply]
  simp only [mulVec, dotProduct, localOp, ite_mul, zero_mul]
  rw [sum_agree s H (fun H' => X (H s) (H' s) * ofLp (prodVec v) H')]
  simp only [Function.update_self, prodVec_apply_update, PiLp.toLp_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro h _; ring

lemma localOp_isHermitian {F : Type} [DecidableEq F] {K : ℕ} (X : Matrix F F ℂ)
    (hX : X.IsHermitian) (s : Fin K) : (localOp X s).IsHermitian := by
  ext H H'
  simp only [conjTranspose_apply, localOp]
  by_cases h : ∀ t, t ≠ s → H t = H' t
  · rw [if_pos (fun t ht => (h t ht).symm), if_pos h]
    have := congrFun (congrFun hX.eq (H s)) (H' s)
    rw [conjTranspose_apply] at this; exact this
  · rw [if_neg (fun h' => h (fun t ht => (h' t ht).symm)), if_neg h, star_zero]

lemma prodVec_update_self_smul {F : Type} [Fintype F] [DecidableEq F] {K : ℕ}
    (v : Fin K → EuclideanSpace ℂ F) (s : Fin K) (c : ℂ) :
    prodVec (Function.update v s (c • v s)) = c • prodVec v := by
  ext H
  rw [prodVec_update_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_smul, Pi.smul_apply]
  simp only [prodVec, PiLp.toLp_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), Finset.sdiff_singleton_eq_erase]
  ring

end CY

namespace CY

open CX

lemma normSq_cast_eq {n : Type} [Fintype n] (v : n → ℂ) : ((normSq v : ℝ) : ℂ) = star v ⬝ᵥ v := by
  simp only [normSq, dotProduct, Pi.star_apply]
  push_cast
  apply Finset.sum_congr rfl; intro i _
  rw [Complex.normSq_eq_conj_mul_self]; rfl

/-- quadratic forms over eigenvector expansions -/
lemma quad_shift {ι : Type} [Fintype ι] {n : ℕ} (N : Matrix ι ι ℂ) (hN : N.IsHermitian)
    (g : Fin n → ι → ℂ) (e : Fin n → ℝ) (hge : ∀ k, N *ᵥ g k = (e k : ℂ) • g k)
    (P σ : ℝ) (hsign : ∀ k, 0 ≤ σ * (P - e k)) (c : Fin n → ℂ) :
    0 ≤ σ * (P * normSq (∑ k, c k • g k) -
      (star (∑ k, c k • g k) ⬝ᵥ (N *ᵥ ∑ k, c k • g k)).re) := by
  have hB : ∀ x y, star (N *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (N *ᵥ y) := by
    intro x y; rw [star_mulVec, ← dotProduct_mulVec, hN.eq]
  have horth : ∀ i k, e i ≠ e k → star (g i) ⬝ᵥ g k = 0 := by
    intro i k hik
    have h1 := hB (g i) (g k)
    rw [hge i, hge k, star_smul, smul_dotProduct, dotProduct_smul] at h1
    simp only [smul_eq_mul] at h1
    have hst : star ((e i : ℂ)) = (e i : ℂ) := by simp [Complex.conj_ofReal]
    rw [hst] at h1
    have : ((e i : ℂ) - e k) * (star (g i) ⬝ᵥ g k) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (by exact_mod_cast sub_eq_zero.mp h) hik
    · exact h
  have hexp : ∀ (a b : Fin n → ℂ), star (∑ k, a k • g k) ⬝ᵥ (∑ k, b k • g k) =
      ∑ i, ∑ k, star (a i) * b k * (star (g i) ⬝ᵥ g k) := by
    intro a b
    simp only [star_sum, star_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro k _; ring
  have hNf : N *ᵥ ∑ k, c k • g k = ∑ k, (c k * e k) • g k := by
    rw [mulVec_sum]; apply Finset.sum_congr rfl; intro k _; rw [mulVec_smul, hge k, smul_smul]
  set d : Fin n → ℂ := fun k => c k * ((Real.sqrt (σ * (P - e k)) : ℝ) : ℂ) with hd
  have key : (σ : ℂ) * ((P : ℂ) * (star (∑ k, c k • g k) ⬝ᵥ ∑ k, c k • g k) -
      star (∑ k, c k • g k) ⬝ᵥ (N *ᵥ ∑ k, c k • g k)) = (normSq (∑ k, d k • g k) : ℂ) := by
    rw [normSq_cast_eq, hNf, hexp, hexp, hexp, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    by_cases hik : e i = e k
    · have hs : ((Real.sqrt (σ * (P - e i)) : ℝ) : ℂ) * ((Real.sqrt (σ * (P - e k)) : ℝ) : ℂ) =
          (σ : ℂ) * ((P : ℂ) - (e k : ℂ)) := by
        rw [hik, ← Complex.ofReal_mul, Real.mul_self_sqrt (hsign k)]; push_cast; ring
      have hst : star (((Real.sqrt (σ * (P - e i)) : ℝ) : ℂ)) =
          ((Real.sqrt (σ * (P - e i)) : ℝ) : ℂ) := by simp [Complex.conj_ofReal]
      simp only [hd, star_mul', hst]
      linear_combination (-(star (c i) * c k * (star (g i) ⬝ᵥ g k))) * hs
    · rw [horth i k hik]; ring
  have hre := congrArg Complex.re key
  have hff : (star (∑ k, c k • g k) ⬝ᵥ ∑ k, c k • g k) = (normSq (∑ k, c k • g k) : ℂ) :=
    (normSq_cast_eq _).symm
  rw [hff] at hre
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_im,
    Complex.sub_im, Complex.mul_im, zero_mul, sub_zero, mul_zero, zero_add] at hre
  have := normSq_nonneg' (∑ k, d k • g k)
  nlinarith [hre]

section Eq11

variable (Ω : BaseModel) (K : ℕ)

noncomputable def eL (j : ℕ) : ℝ := if j ≤ Ω.dom then (j : ℝ) else 0

lemma eL_nonneg (j : ℕ) : 0 ≤ eL Ω j := by unfold eL; split_ifs <;> positivity

lemma eL_le (j : ℕ) : eL Ω j ≤ j := by unfold eL; split_ifs <;> simp

lemma saltLam_prodVec (s : Fin K) (j : Fin K → ℕ) (v : Fin K → EuclideanSpace ℂ Ω.space.F)
    (hv : ∀ t, v t ∈ Ω.Dexact (j t)) :
    saltLam Ω K s *ᵥ ofLp (prodVec v) = ((eL Ω (j s) : ℝ) : ℂ) • ofLp (prodVec v) := by
  unfold saltLam
  rw [localOp_prodVec, Lam_on_Dexact Ω _ (by simpa using hv s)]
  have : (toLp 2 ((if j s ≤ Ω.dom then (j s : ℂ) else 0) • ofLp (v s)) :
      EuclideanSpace ℂ Ω.space.F) = (if j s ≤ Ω.dom then (j s : ℂ) else 0) • v s := by
    rw [WithLp.toLp_smul, toLp_ofLp]
  rw [this, prodVec_update_self_smul, WithLp.ofLp_smul]
  congr 1
  unfold eL; split_ifs <;> simp

lemma N_isHermitian : (∑ s : Fin K, saltLam Ω K s).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_sum]
  apply Finset.sum_congr rfl; intro s _
  exact (localOp_isHermitian _ (Lam_isHermitian Ω) s).eq

/-- the generators of `L^(K)_P` -/
def genSet (P : ℕ) : Set (EuclideanSpace ℂ (Fin K → Ω.space.F)) :=
  {w | ∃ (j : Fin K → ℕ) (v : Fin K → EuclideanSpace ℂ Ω.space.F),
    ∑ s, j s ≤ P ∧ (∀ s, v s ∈ Ω.Dexact (j s)) ∧ w = prodVec v}

/-- generic bound for elements of `L^(K)_P` and an observable diagonal on the generators -/
lemma quad_saltedL (P : ℕ) (Nm : Matrix (Fin K → Ω.space.F) (Fin K → Ω.space.F) ℂ)
    (hN : Nm.IsHermitian) (ev : (Fin K → ℕ) → ℝ)
    (hev : ∀ (j : Fin K → ℕ) (v : Fin K → EuclideanSpace ℂ Ω.space.F),
      (∀ s, v s ∈ Ω.Dexact (j s)) → Nm *ᵥ ofLp (prodVec v) = ((ev j : ℝ) : ℂ) • ofLp (prodVec v))
    (Q σ : ℝ) (hsign : ∀ j : Fin K → ℕ, ∑ s, j s ≤ P → 0 ≤ σ * (Q - ev j))
    (f : EuclideanSpace ℂ (Fin K → Ω.space.F)) (hf : f ∈ saltedL Ω K P) :
    0 ≤ σ * (Q * normSq (ofLp f) - (star (ofLp f) ⬝ᵥ (Nm *ᵥ ofLp f)).re) := by
  obtain ⟨n, c, g, hfg⟩ := Submodule.mem_span_set'.mp hf
  have hg : ∀ i, ∃ (j : Fin K → ℕ) (v : Fin K → EuclideanSpace ℂ Ω.space.F),
      ∑ s, j s ≤ P ∧ (∀ s, v s ∈ Ω.Dexact (j s)) ∧ (g i : EuclideanSpace ℂ _) = prodVec v :=
    fun i => (g i).2
  choose j v hjP hv hgv using hg
  have hf' : ofLp f = ∑ i, c i • ofLp (prodVec (v i)) := by
    rw [← hfg]; simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, hgv]
  rw [hf']
  exact quad_shift Nm hN (fun i => ofLp (prodVec (v i))) (fun i => ev (j i))
    (fun i => hev (j i) (v i) (hv i)) Q σ (fun i => hsign (j i) (hjP i)) c

end Eq11

end CY

namespace CY

open CX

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


lemma expect_tensorId_slices {F A : Type} [Fintype F] [Fintype A] [DecidableEq A]
    (X : Matrix F F ℂ) (ψ : F × A → ℂ) :
    expect (tensorId A X) ψ = ∑ a, star (fun H => ψ (H, a)) ⬝ᵥ (X *ᵥ fun H => ψ (H, a)) := by
  unfold expect
  simp only [dotProduct, Pi.star_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro H _
  rw [tensorId_mulVec_apply]

lemma normSq_slices {F A : Type} [Fintype F] [Fintype A] (ψ : F × A → ℂ) :
    normSq ψ = ∑ a, normSq (fun H => ψ (H, a)) := by
  unfold normSq; rw [Fintype.sum_prod_type, Finset.sum_comm]

section E3

variable (Ω : BaseModel) (K : ℕ)

/-- Eq. (11): `Σ_s ⟨ψ|Λ_s|ψ⟩ ≤ P ‖ψ‖²` on `L^(K)_P ⊗ H_A` -/
lemma eq11 {A : Type} [Fintype A] [DecidableEq A] (P : ℕ) (ψ : (Fin K → Ω.space.F) × A → ℂ)
    (hψ : ∀ a, (toLp 2 (fun H => ψ (H, a)) : EuclideanSpace ℂ _) ∈ saltedL Ω K P) :
    ∑ s, (expect (tensorId A (saltLam Ω K s)) ψ).re ≤ P * normSq ψ := by
  have hev : ∀ (j : Fin K → ℕ) (v : Fin K → EuclideanSpace ℂ Ω.space.F),
      (∀ s, v s ∈ Ω.Dexact (j s)) → (∑ s, saltLam Ω K s) *ᵥ ofLp (prodVec v) =
        (((∑ s, eL Ω (j s)) : ℝ) : ℂ) • ofLp (prodVec v) := by
    intro j v hv
    rw [sum_mulVec]
    simp only [saltLam_prodVec Ω K _ j v hv, ← Finset.sum_smul]
    push_cast; rfl
  have hsign : ∀ j : Fin K → ℕ, ∑ s, j s ≤ P → 0 ≤ (1 : ℝ) * ((P : ℝ) - ∑ s, eL Ω (j s)) := by
    intro j hj
    have h1 : ∑ s, eL Ω (j s) ≤ ∑ s, (j s : ℝ) := Finset.sum_le_sum fun s _ => eL_le Ω (j s)
    have h2 : (∑ s, (j s : ℝ)) ≤ P := by exact_mod_cast hj
    linarith
  have ha : ∀ a, (star (fun H => ψ (H, a)) ⬝ᵥ ((∑ s, saltLam Ω K s) *ᵥ fun H => ψ (H, a))).re ≤
      P * normSq (fun H => ψ (H, a)) := by
    intro a
    have := quad_saltedL Ω K P (∑ s, saltLam Ω K s) (N_isHermitian Ω K)
      (fun j => ∑ s, eL Ω (j s)) hev P 1 hsign _ (hψ a)
    simp only [toLp_ofLp, one_mul, WithLp.ofLp_toLp] at this
    linarith
  have hsum : ∑ s, (expect (tensorId A (saltLam Ω K s)) ψ).re =
      ∑ a, (star (fun H => ψ (H, a)) ⬝ᵥ ((∑ s, saltLam Ω K s) *ᵥ fun H => ψ (H, a))).re := by
    simp only [expect_tensorId_slices, Complex.re_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    rw [sum_mulVec, dotProduct_sum, Complex.re_sum]
  rw [hsum, normSq_slices, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => ha a

lemma Ls_nonneg {A : Type} [Fintype A] [DecidableEq A] (P : ℕ) (ψ : (Fin K → Ω.space.F) × A → ℂ)
    (hψ : ∀ a, (toLp 2 (fun H => ψ (H, a)) : EuclideanSpace ℂ _) ∈ saltedL Ω K P) (s : Fin K) :
    0 ≤ (expect (tensorId A (saltLam Ω K s)) ψ).re := by
  rw [expect_tensorId_slices, Complex.re_sum]
  apply Finset.sum_nonneg; intro a _
  have := quad_saltedL Ω K P (saltLam Ω K s) (localOp_isHermitian _ (Lam_isHermitian Ω) s)
    (fun j => eL Ω (j s)) (fun j v hv => saltLam_prodVec Ω K s j v hv) 0 (-1)
    (fun j _ => by have := eL_nonneg Ω (j s); linarith) _ (hψ a)
  simp only [toLp_ofLp, zero_mul, zero_sub, WithLp.ofLp_toLp] at this
  linarith

end E3

end CY

namespace CY

open CX

lemma expect_unit {ι : Type} [Fintype ι] (X : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    expect (tensorId Unit X) (fun p : ι × Unit => ψ p.1) = expect X ψ := by
  unfold expect
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Finset.univ_unique,
    Finset.sum_singleton]
  apply Finset.sum_congr rfl; intro i _
  rw [tensorId_mulVec_apply]

lemma unit_isUnitVec {ι : Type} [Fintype ι] (ψ : ι → ℂ) (h : normSq ψ = 1) :
    IsUnitVec (fun p : ι × Unit => ψ p.1) := by
  unfold IsUnitVec
  rw [← h]; unfold normSq
  simp only [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]

lemma expect_avg {ι σ : Type} [Fintype ι] [Fintype σ] (c : ℂ) (Ms : σ → Matrix ι ι ℂ)
    (ψ : ι → ℂ) : expect (c • ∑ s, Ms s) ψ = c * ∑ s, expect (Ms s) ψ := by
  unfold expect
  rw [smul_mulVec, sum_mulVec, dotProduct_smul, dotProduct_sum, smul_eq_mul]

lemma expect_sandwich {ι : Type} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι ℂ)
    (hX : X.IsHermitian) (v : ι → ℂ) (hv : X *ᵥ v = v) : expect (X * Y * X) v = expect Y v := by
  unfold expect
  rw [← mulVec_mulVec, ← mulVec_mulVec, hv, dotProduct_mulVec]
  congr 1
  rw [← hX.eq, ← star_mulVec, hv]

lemma purOp_herm {Ωs : OracleSpace} (G' : Game Ωs) (hG' : G'.WF) {T : ℕ} {A : Type}
    [Fintype A] [DecidableEq A] (alg : OnlineAlg G'.Pub T A) (halg : alg.WF) :
    (purOp G' alg).IsHermitian := by
  have hE := fun H => ((theorem_3_3 Ωs G' hG' T A alg halg).1 H).1
  ext r c
  simp only [conjTranspose_apply, purOp]
  by_cases h : r.1 = c.1
  · rw [if_pos h.symm, if_pos h, h]
    have := congrFun (congrFun (hE c.1).eq r.2) c.2
    rw [conjTranspose_apply] at this
    exact this
  · rw [if_neg (fun h' => h h'.symm), if_neg h, star_zero]


end CY

namespace CY

section G1

lemma omega_add' (m a b : ℕ) : omega m (a + b) = omega m a * omega m b := by
  unfold omega; push_cast; rw [← Complex.exp_add]; congr 1; ring

lemma omega_zero' (m : ℕ) : omega m 0 = 1 := by simp [omega]

lemma omega_sum' {ι : Type} (m : ℕ) (s : Finset ι) (a : ι → ℕ) :
    omega m (∑ i ∈ s, a i) = ∏ i ∈ s, omega m (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [omega_zero']
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, omega_add', ih]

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


variable (Ω : BaseModel)

lemma starProj_split {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (K L : Submodule ℂ E) (hKL : K ≤ L) (f : E) :
    L.starProjection f = K.starProjection f + (L ⊓ Kᗮ).starProjection f := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact L.add_mem (hKL (K.starProjection_apply_mem f))
      (Submodule.mem_inf.mp ((L ⊓ Kᗮ).starProjection_apply_mem f)).1
  · intro w hw
    have hL := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hKL
    rw [← hL] at hw
    obtain ⟨wK, hwK, wD, hwD, rfl⟩ := Submodule.mem_sup.mp hw
    have hwD' : wD ∈ L ⊓ Kᗮ := by rw [inf_comm]; exact hwD
    have hPD : (L ⊓ Kᗮ).starProjection f ∈ Kᗮ :=
      (Submodule.mem_inf.mp ((L ⊓ Kᗮ).starProjection_apply_mem f)).2
    have e1 : inner ℂ (f - K.starProjection f) wK = 0 :=
      Submodule.starProjection_inner_eq_zero (K := K) f wK hwK
    have e2 : inner ℂ ((L ⊓ Kᗮ).starProjection f) wK = 0 := by
      rw [← inner_conj_symm, (Submodule.mem_orthogonal _ _).mp hPD wK hwK, map_zero]
    have e3 : inner ℂ (f - (L ⊓ Kᗮ).starProjection f) wD = 0 :=
      Submodule.starProjection_inner_eq_zero (K := L ⊓ Kᗮ) f wD hwD'
    have e4 : inner ℂ (K.starProjection f) wD = 0 :=
      (Submodule.mem_orthogonal _ _).mp (Submodule.mem_inf.mp hwD').2 _
        (K.starProjection_apply_mem f)
    have : f - (K.starProjection f + (L ⊓ Kᗮ).starProjection f) =
        (f - K.starProjection f) - (L ⊓ Kᗮ).starProjection f := by abel
    rw [inner_add_right, this, inner_sub_left, e1, e2, sub_zero, zero_add]
    have : f - K.starProjection f - (L ⊓ Kᗮ).starProjection f =
        (f - (L ⊓ Kᗮ).starProjection f) - K.starProjection f := by abel
    rw [this, inner_sub_left, e3, e4, sub_zero]

lemma starProj_sum (m : ℕ) (f : EuclideanSpace ℂ Ω.space.F) :
    ∑ j ∈ Finset.range (m + 1), (Ω.Dexact j).starProjection f = (Ω.L m).starProjection f := by
  induction m with
  | zero => simp [BaseModel.Dexact]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, starProj_split (Ω.L m) (Ω.L (m + 1)) (baseL_mono Ω (by omega)) f]
    congr 2
    all_goals (unfold BaseModel.Dexact; rw [if_neg (by omega), Nat.add_sub_cancel])


end G1

lemma basis_expand {ι : Type} [Fintype ι] [DecidableEq ι] (x : EuclideanSpace ℂ ι) :
    x = ∑ i0, (ofLp x i0) • (toLp 2 (fun i => if i = i0 then (1 : ℂ) else 0) :
      EuclideanSpace ℂ ι) := by
  ext i
  simp [Finset.sum_apply]

lemma qrom_basis_mem (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (H1 : Fin N → Fin M) :
    (toLp 2 (fun i : Fin N → Fin M => if i = H1 then (1 : ℂ) else 0) :
      EuclideanSpace ℂ (Fin N → Fin M)) ∈ funL N M N := by
  set κ : ℂ := ((Real.sqrt ((M : ℝ) ^ N))⁻¹ : ℂ) with hκ
  have hκ0 : κ ≠ 0 := by
    have h1 : (0 : ℝ) < (M : ℝ) ^ N := pow_pos (by exact_mod_cast hM) N
    have : (0 : ℝ) < Real.sqrt ((M : ℝ) ^ N) := Real.sqrt_pos.mpr h1
    simp [κ, this.ne']
  set c : Fin N → Fin M → ℂ := fun x u =>
    (1 / (M : ℂ)) * omega M ((u : ℕ) * (M - (H1 x : ℕ))) with hc
  have hind : ∀ H : Fin N → Fin M, (if H = H1 then (1 : ℂ) else 0) =
      ∑ D : Fin N → Fin M, (∏ x, c x (D x)) * omega M (∑ x, (D x : ℕ) * (H x : ℕ)) := by
    intro H
    have h1 : (if H = H1 then (1 : ℂ) else 0) = ∏ x, (if H x = H1 x then (1 : ℂ) else 0) := by
      rw [Finset.prod_boole]
      congr 1
      apply propext
      constructor
      · rintro rfl; intro x _; rfl
      · intro h; funext x; exact h x (Finset.mem_univ x)
    rw [h1]
    simp only [indicator_eq_sum M hM (H _) (H1 _)]
    rw [Finset.prod_univ_sum]
    apply Finset.sum_congr rfl; intro D _
    rw [omega_sum', ← Finset.prod_mul_distrib]
  have heq : (toLp 2 (fun i : Fin N → Fin M => if i = H1 then (1 : ℂ) else 0) :
      EuclideanSpace ℂ (Fin N → Fin M)) =
      ∑ D : Fin N → Fin M, ((∏ x, c x (D x)) / κ) • fourierState N M D := by
    ext H
    rw [PiLp.toLp_apply, hind H]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, fourierState, PiLp.toLp_apply]
    apply Finset.sum_congr rfl; intro D _
    rw [← hκ]
    field_simp
  rw [heq]
  refine Submodule.sum_mem _ fun D _ => Submodule.smul_mem _ _ ?_
  apply Submodule.subset_span
  refine ⟨⟨D, ?_⟩, rfl⟩
  unfold dbSize
  calc (Finset.univ.filter fun x => (D x : ℕ) ≠ 0).card ≤ Finset.univ.card :=
        Finset.card_filter_le _ _
    _ = N := by simp

lemma perm_basis_mem (N : ℕ) (hN : 0 < N) (H1 : Equiv.Perm (Fin N)) :
    (toLp 2 (fun i : Equiv.Perm (Fin N) => if i = H1 then (1 : ℂ) else 0) :
      EuclideanSpace ℂ (Equiv.Perm (Fin N))) ∈ permL N N := by
  set α0 : Fin N → Option (Fin N) := fun x => some (H1 x)
  have hpp : IsPartialPerm α0 := by
    intro x y z hx hy
    simp only [α0, Option.some.injEq] at hx hy
    exact H1.injective (hx.trans hy.symm)
  have hsz : ppSize α0 = N := by simp [ppSize, α0]
  have hcons : ∀ H, ppConsistent α0 H ↔ H = H1 := by
    intro H
    constructor
    · intro h; ext x; exact congrArg Fin.val (h x (H1 x) rfl)
    · rintro rfl x z hz; simp only [α0, Option.some.injEq] at hz; exact hz
  have heq : vState N α0 =
      (toLp 2 (fun i : Equiv.Perm (Fin N) => if i = H1 then (1 : ℂ) else 0) :
        EuclideanSpace ℂ (Equiv.Perm (Fin N))) := by
    unfold vState
    ext H
    simp only [PiLp.toLp_apply]
    by_cases h : H = H1
    · rw [if_pos ((hcons H).mpr h), if_pos h, hsz, Nat.sub_self]; simp
    · rw [if_neg (fun h' => h ((hcons H).mp h')), if_neg h]
  rw [← heq]
  exact Submodule.subset_span ⟨⟨α0, hpp, by rw [hsz]⟩, rfl⟩


lemma L_top (Ω : BaseModel) : Ω.L Ω.dom = ⊤ := by
  cases Ω with
  | qrom N M hN hM =>
    show funL N M N = ⊤
    rw [Submodule.eq_top_iff']
    intro x
    rw [basis_expand x]
    exact Submodule.sum_mem _ fun H0 _ => Submodule.smul_mem _ _ (qrom_basis_mem N M hN hM H0)
  | qrpm N hN =>
    show permL N N = ⊤
    rw [Submodule.eq_top_iff']
    intro x
    rw [basis_expand x]
    exact Submodule.sum_mem _ fun H0 _ => Submodule.smul_mem _ _ (perm_basis_mem N hN H0)

lemma decomp (Ω : BaseModel) (f : EuclideanSpace ℂ Ω.space.F) :
    ∑ j ∈ Finset.range (Ω.dom + 1), (Ω.Dexact j).starProjection f = f := by
  rw [starProj_sum, L_top]
  exact Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top


lemma Dexact_bot (Ω : BaseModel) {j : ℕ} (hj : Ω.dom < j) : Ω.Dexact j = ⊥ := by
  unfold BaseModel.Dexact
  rw [if_neg (by omega)]
  have h1 : Ω.L (j - 1) = ⊤ := by
    apply eq_top_iff.mpr
    rw [← L_top Ω]
    exact baseL_mono Ω (by omega)
  rw [h1, Submodule.top_orthogonal_eq_bot, inf_bot_eq]

end CY

namespace CY

open CX

section G2

variable {Ω0 : OracleSpace} (G0 : Game Ω0) (K : ℕ) (hK : 0 < K)

lemma saltedFixed_WF (hG : G0.WF) (s : Fin K) : (saltedFixed G0 K hK s).WF := by
  obtain ⟨hinit, hs, hi, hv⟩ := hG
  refine ⟨?_, saltLift_WF G0 K hK _ hs, saltIface_WF G0 K hK hi, saltLift_WF G0 K hK _ hv⟩
  unfold IsUnitVec at hinit ⊢
  show ∑ x : (Fin K × G0.C) × SaltPub G0 K, Complex.normSq ((if x.1.1 = s then (1 : ℂ) else 0) *
    (if x.2.1.1 = x.1.1 ∧ x.2.1.2.1 = x.1.1 ∧ x.2.1.2.2 = Ω0.q0 then 1 else 0) *
    G0.init (x.1.2, x.2.2)) = 1
  have key : ∀ x : (Fin K × G0.C) × SaltPub G0 K,
      Complex.normSq ((if x.1.1 = s then (1 : ℂ) else 0) *
        (if x.2.1.1 = x.1.1 ∧ x.2.1.2.1 = x.1.1 ∧ x.2.1.2.2 = Ω0.q0 then 1 else 0) *
        G0.init (x.1.2, x.2.2)) =
      (if x.1.1 = s then 1 else 0) * ((if x.2.1 = (x.1.1, x.1.1, Ω0.q0) then 1 else 0) *
        Complex.normSq (G0.init (x.1.2, x.2.2))) := by
    intro x
    obtain ⟨⟨s0, cb⟩, ⟨⟨s1, s2, q⟩, pb⟩⟩ := x
    simp only [Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl (fun x _ => key x)]
  rw [Fintype.sum_prod_type]
  have inner : ∀ (sc : Fin K × G0.C), ∑ y : SaltPub G0 K,
      (if sc.1 = s then (1 : ℝ) else 0) * ((if y.1 = (sc.1, sc.1, Ω0.q0) then (1 : ℝ) else 0) *
        Complex.normSq (G0.init (sc.2, y.2))) =
      (if sc.1 = s then 1 else 0) * ∑ pb : G0.Pub, Complex.normSq (G0.init (sc.2, pb)) := by
    intro sc
    rw [← Finset.mul_sum]
    congr 1
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (sc.1, sc.1, Ω0.q0)]
    · simp
    · intro b _ hb; apply Finset.sum_eq_zero; intro pb _; simp [hb]
    · simp
  simp only [inner]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
  · simp only [if_true, one_mul]
    rw [← hinit, Fintype.sum_prod_type]
  · intro b _ hb; simp [hb]
  · simp

end G2

lemma localOp_mul {F : Type} [Fintype F] [DecidableEq F] {K : ℕ} (X Y : Matrix F F ℂ) (s : Fin K) :
    localOp X s * localOp Y s = localOp (X * Y) s := by
  ext H H''
  simp only [Matrix.mul_apply, localOp]
  have e : ∀ H' : Fin K → F, (if ∀ t, t ≠ s → H t = H' t then X (H s) (H' s) else 0) *
      (if ∀ t, t ≠ s → H' t = H'' t then Y (H' s) (H'' s) else 0) =
      if ∀ t, t ≠ s → H t = H' t then X (H s) (H' s) *
        (if ∀ t, t ≠ s → H' t = H'' t then Y (H' s) (H'' s) else 0) else 0 := by
    intro H'; split_ifs <;> simp
  simp only [e]
  rw [sum_agree s H (fun H' => X (H s) (H' s) *
    (if ∀ t, t ≠ s → H' t = H'' t then Y (H' s) (H'' s) else 0))]
  simp only [Function.update_self]
  by_cases h : ∀ t, t ≠ s → H t = H'' t
  · rw [if_pos h]
    apply Finset.sum_congr rfl; intro h0 _
    rw [if_pos]
    intro t ht; rw [Function.update_of_ne ht]; exact h t ht
  · rw [if_neg h]
    apply Finset.sum_eq_zero; intro h0 _
    rw [if_neg, mul_zero]
    intro h'; apply h; intro t ht
    have := h' t ht
    rw [Function.update_of_ne ht] at this; exact this

lemma projMat_idem {ι : Type} [Fintype ι] [DecidableEq ι] (K : Submodule ℂ (EuclideanSpace ℂ ι)) :
    projMat K * projMat K = projMat K := by
  unfold projMat
  rw [← map_mul]
  congr 1
  exact (Submodule.isIdempotentElem_starProjection K).eq

section Eq12

variable (Ω : BaseModel) (K : ℕ)

lemma saltProjEq_isHermitian (s : Fin K) (j : ℕ) : (saltProjEq Ω K s j).IsHermitian :=
  localOp_isHermitian _ (projMat_isHermitian' _) s

lemma saltProjEq_idem (s : Fin K) (j : ℕ) :
    saltProjEq Ω K s j * saltProjEq Ω K s j = saltProjEq Ω K s j := by
  unfold saltProjEq
  rw [localOp_mul, BaseModel.projEq, projMat_idem]

lemma saltProjEq0_prodVec (s : Fin K) (j : Fin K → ℕ) (v : Fin K → EuclideanSpace ℂ Ω.space.F)
    (hv : ∀ t, v t ∈ Ω.Dexact (j t)) :
    saltProjEq Ω K s 0 *ᵥ ofLp (prodVec v) = (if j s = 0 then (1 : ℂ) else 0) • ofLp (prodVec v) := by
  unfold saltProjEq
  rw [localOp_prodVec, projEq_on_Dexact Ω _ (by simpa using hv s)]
  have : (toLp 2 (if j s = 0 then ofLp (v s) else 0) : EuclideanSpace ℂ Ω.space.F) =
      (if j s = 0 then (1 : ℂ) else 0) • v s := by
    split_ifs <;> simp
  rw [this, prodVec_update_self_smul, WithLp.ofLp_smul]

/-- Eq. (12): `⟨ψ|(I − Π_{s,=0})|ψ⟩ ≤ ⟨ψ|Λ_s|ψ⟩` on `L^(K)_P ⊗ H_A` -/
lemma eq12 {A : Type} [Fintype A] [DecidableEq A] (P : ℕ) (ψ : (Fin K → Ω.space.F) × A → ℂ)
    (hψ : ∀ a, (toLp 2 (fun H => ψ (H, a)) : EuclideanSpace ℂ _) ∈ saltedL Ω K P) (s : Fin K) :
    0 ≤ (expect (tensorId A (saltLam Ω K s - (1 - saltProjEq Ω K s 0))) ψ).re := by
  rw [expect_tensorId_slices, Complex.re_sum]
  apply Finset.sum_nonneg; intro a _
  have hNH : (saltLam Ω K s - (1 - saltProjEq Ω K s 0)).IsHermitian := by
    unfold Matrix.IsHermitian
    have h1 : (saltLam Ω K s)ᴴ = saltLam Ω K s := (localOp_isHermitian _ (Lam_isHermitian Ω) s).eq
    rw [conjTranspose_sub, conjTranspose_sub, conjTranspose_one, h1,
      (saltProjEq_isHermitian Ω K s 0).eq]
  have hev : ∀ (j : Fin K → ℕ) (v : Fin K → EuclideanSpace ℂ Ω.space.F),
      (∀ t, v t ∈ Ω.Dexact (j t)) →
      (saltLam Ω K s - (1 - saltProjEq Ω K s 0)) *ᵥ ofLp (prodVec v) =
        (((if j s ≤ Ω.dom then (j s : ℝ) - (if j s = 0 then 0 else 1) else 0) : ℝ) : ℂ) •
          ofLp (prodVec v) := by
    intro j v hv
    by_cases hj : j s ≤ Ω.dom
    · rw [sub_mulVec, sub_mulVec, one_mulVec, saltLam_prodVec Ω K s j v hv,
        saltProjEq0_prodVec Ω K s j v hv, if_pos hj]
      unfold eL
      rw [if_pos hj]
      by_cases h0 : j s = 0
      · simp only [h0, if_true]; push_cast; simp
      · simp only [h0, if_false]; push_cast
        ext H; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    · have hv0 : v s = 0 := by
        have := hv s
        rw [Dexact_bot Ω (by omega)] at this
        exact (Submodule.mem_bot ℂ).mp this
      have hp : ofLp (prodVec v) = 0 := by
        funext H
        simp only [prodVec, PiLp.toLp_apply, Pi.zero_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ s) (by rw [hv0]; rfl)
      rw [hp, mulVec_zero, smul_zero]
  have := quad_saltedL Ω K P _ hNH _ hev 0 (-1) (fun j _ => by
    split_ifs with h1 h2 <;> simp <;> omega) _ (hψ a)
  simp only [toLp_ofLp, zero_mul, zero_sub, WithLp.ofLp_toLp] at this
  linarith

end Eq12

end CY

namespace CY

open CX

/-- a trivial online algorithm -/
def trivAlg (Pub : Type) [Fintype Pub] [DecidableEq Pub] (T : ℕ) : OnlineAlg Pub T Unit where
  W := Unit
  w0 := ()
  t := 0
  ht := Nat.zero_le T
  U := fun _ => 1
  ctrl := fun _ _ => false

lemma trivAlg_WF (Pub : Type) [Fintype Pub] [DecidableEq Pub] (T : ℕ) : (trivAlg Pub T).WF :=
  fun _ _ => by
    show (1 : Matrix (Pub × Unit × Unit) (Pub × Unit × Unit) ℂ) ∈ Matrix.unitaryGroup _ ℂ
    exact one_mem _

lemma density_one : IsDensity (1 : Matrix Unit Unit ℂ) :=
  ⟨Matrix.PosSemidef.one, by simp⟩

lemma ub_nonneg {Ωs : OracleSpace} (G : Game Ωs) (hG : G.WF) (T : ℕ) (ν : ℝ)
    (hU : IsUniformBound G T ν) : 0 ≤ ν := by
  have h1 := hU Unit inferInstance inferInstance (trivAlg G.Pub T) (trivAlg_WF G.Pub T) 1
    density_one
  rw [(theorem_3_3 Ωs G hG T Unit (trivAlg G.Pub T) (trivAlg_WF G.Pub T)).2.2.1 (fun _ => 1)
    (fun _ => density_one)] at h1
  exact le_trans (norm_nonneg _) h1

lemma trace_outer_mul {ι : Type} [Fintype ι] (χ : ι → ℂ) (E : Matrix ι ι ℂ) :
    Matrix.trace (vecMulVec χ (star χ) * E) = expect E χ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, expect, dotProduct,
    mulVec, Pi.star_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  ring

lemma trace_outer {ι : Type} [Fintype ι] (χ : ι → ℂ) :
    Matrix.trace (vecMulVec χ (star χ)) = (normSq χ : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply, normSq]
  push_cast
  apply Finset.sum_congr rfl; intro i _
  rw [Complex.normSq_eq_conj_mul_self, mul_comm]; rfl

section Psi0

variable (Ω : BaseModel) (G : Game Ω.space) (K : ℕ) (hK : 0 < K) (s : Fin K)

lemma psi0_bound (hG : G.WF) (T : ℕ) (ν : ℝ) (hU : IsUniformBound G T ν) {A : Type} [Fintype A]
    [DecidableEq A] (alg : OnlineAlg (SaltPub G K) T A) (halg : alg.WF)
    (ψ0 : (Fin K → Ω.space.F) × A → ℂ)
    (hfix : tensorId A (saltProjEq Ω K s 0) *ᵥ ψ0 = ψ0) :
    ‖expect (purOp (saltedFixed G K hK s) alg) ψ0‖ ≤ ν * normSq ψ0 := by
  obtain ⟨alg', halg', h'⟩ := (lemma_4_3 Ω G hG K hK s T).1 A alg halg Unit
  set ψ0' : ((Fin K → Ω.space.F) × A) × Unit → ℂ := fun p => ψ0 p.1 with hψ0'
  have hfix' : tensorId Unit (tensorId A (saltProjEq Ω K s 0)) *ᵥ ψ0' = ψ0' := by
    funext p
    rw [tensorId_mulVec_apply]
    simp only [hψ0']
    exact congrFun hfix p.1
  obtain ⟨χ, hfac, heq⟩ := h' ψ0' hfix'
  have e1 : expect (tensorId Unit (purOp (saltedFixed G K hK s) alg)) ψ0' =
      expect (purOp (saltedFixed G K hK s) alg) ψ0 := expect_unit _ ψ0
  rw [e1] at heq
  -- the norms agree
  have hcard : (0 : ℝ) < Fintype.card Ω.space.F := by exact_mod_cast Fintype.card_pos
  have hu : Complex.normSq (unifAmp Ω.space.F) = 1 / (Fintype.card Ω.space.F : ℝ) := by
    unfold unifAmp
    rw [map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt hcard.le, one_div]
  have hnorm : normSq ψ0 = normSq χ := by
    have h1 : ∀ H a, Complex.normSq (ψ0 (H, a)) =
        1 / (Fintype.card Ω.space.F : ℝ) * Complex.normSq (χ (fun t => H t.1, a, ())) := by
      intro H a
      have := hfac H a ()
      simp only [hψ0'] at this
      rw [this, map_mul, hu]
    unfold normSq
    rw [Fintype.sum_prod_type]
    simp only [h1]
    rw [← Fintype.sum_equiv (Equiv.funSplitAt s Ω.space.F).symm
      (fun p => ∑ a, 1 / (Fintype.card Ω.space.F : ℝ) * Complex.normSq (χ (p.2, a, ())))
      (fun H => ∑ a, 1 / (Fintype.card Ω.space.F : ℝ) *
        Complex.normSq (χ (fun t => H t.1, a, ()))) (fun p => by
          have : (fun t : {t : Fin K // t ≠ s} => ((Equiv.funSplitAt s Ω.space.F).symm p) t.1) =
              p.2 := by
            funext t
            simp [Equiv.funSplitAt, Equiv.piSplitAt, t.2]
          rw [this])]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [← Finset.mul_sum]
    rw [← mul_assoc, mul_one_div_cancel hcard.ne', one_mul]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro R _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    simp
  by_cases hχ : normSq χ = 0
  · have hχ0 : χ = 0 := by
      funext i
      have : Complex.normSq (χ i) = 0 := by
        have hle := Finset.single_le_sum (f := fun i => Complex.normSq (χ i))
          (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
        unfold normSq at hχ
        linarith [Complex.normSq_nonneg (χ i)]
      exact Complex.normSq_eq_zero.mp this
    have : expect (purOp (saltedFixed G K hK s) alg) ψ0 = 0 := by
      rw [heq, hχ0]; simp [expect]
    rw [this, norm_zero, hnorm, hχ, mul_zero]
  · have hn : 0 < normSq χ := lt_of_le_of_ne (normSq_nonneg' χ) (Ne.symm hχ)
    set ρ : Matrix (({t : Fin K // t ≠ s} → Ω.space.F) × A × Unit)
        (({t : Fin K // t ≠ s} → Ω.space.F) × A × Unit) ℂ :=
      ((1 / normSq χ : ℝ) : ℂ) • vecMulVec χ (star χ) with hρ
    have hρd : IsDensity ρ := by
      refine ⟨?_, ?_⟩
      · rw [hρ]
        have := (posSemidef_vecMulVec_self_star χ).smul (a := ((1 / normSq χ : ℝ) : ℂ))
          (by rw [Complex.zero_le_real]; positivity)
        exact this
      · rw [hρ, Matrix.trace_smul, trace_outer, smul_eq_mul, ← Complex.ofReal_mul,
          one_div_mul_cancel hχ, Complex.ofReal_one]
    have h3 := (theorem_3_3 Ω.space G hG T _ alg' halg').2.2.1 (fun _ => ρ) (fun _ => hρd)
    have h4 := hU _ inferInstance inferInstance alg' halg' ρ hρd
    rw [h3] at h4
    have htr : ∀ H, Matrix.trace (ρ * gameOp G alg' H) =
        ((1 / normSq χ : ℝ) : ℂ) * expect (gameOp G alg' H) χ := by
      intro H
      rw [hρ, Matrix.smul_mul, Matrix.trace_smul, trace_outer_mul, smul_eq_mul]
    simp only [htr] at h4
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (Fintype.card Ω.space.F : ℂ)), mul_assoc,
      ← heq, norm_mul] at h4
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h4
    rw [hnorm]
    have : ‖expect (purOp (saltedFixed G K hK s) alg) ψ0‖ =
        normSq χ * (1 / normSq χ * ‖expect (purOp (saltedFixed G K hK s) alg) ψ0‖) := by
      field_simp
    rw [this, mul_comm ν]
    exact mul_le_mul_of_nonneg_left h4 hn.le

end Psi0

end CY

namespace CY

open CX

section G4gen

lemma normSq_cast_eq' {n : Type} [Fintype n] (v : n → ℂ) : normSq v = (star v ⬝ᵥ v).re := by
  rw [← normSq_cast_eq, Complex.ofReal_re]

lemma dot_le_nrm' {ι : Type} [Fintype ι] (u w : ι → ℂ) :
    ‖star u ⬝ᵥ w‖ ≤ ‖(toLp 2 u : EuclideanSpace ℂ ι)‖ * ‖(toLp 2 w : EuclideanSpace ℂ ι)‖ := by
  have h1 : star u ⬝ᵥ w = inner ℂ (toLp 2 u : EuclideanSpace ℂ ι) (toLp 2 w) := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rw [h1]; exact norm_inner_le_norm _ _

lemma bil_le {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (hM : opNorm M ≤ 1)
    (u w : ι → ℂ) : ‖star u ⬝ᵥ (M *ᵥ w)‖ ≤
      ‖(toLp 2 u : EuclideanSpace ℂ ι)‖ * ‖(toLp 2 w : EuclideanSpace ℂ ι)‖ := by
  calc _ ≤ ‖(toLp 2 u : EuclideanSpace ℂ ι)‖ * ‖(toLp 2 (M *ᵥ w) : EuclideanSpace ℂ ι)‖ :=
        dot_le_nrm' _ _
    _ ≤ ‖(toLp 2 u : EuclideanSpace ℂ ι)‖ * (1 * ‖(toLp 2 w : EuclideanSpace ℂ ι)‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact (norm_mulVec_le M w).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
    _ = _ := by ring

lemma purOp_opNorm_le {Ωs : OracleSpace} (G : Game Ωs) (hG : G.WF) {T : ℕ} {A : Type}
    [Fintype A] [DecidableEq A] (alg : OnlineAlg G.Pub T A) (halg : alg.WF) :
    opNorm (purOp G alg) ≤ 1 := by
  have hE := fun H => ((theorem_3_3 Ωs G hG T A alg halg).1 H).2
  apply opNorm_le_of _ 1 zero_le_one
  intro v
  rw [one_pow, one_mul]
  have e : ∀ p : Ωs.F × A, (purOp G alg *ᵥ v) p = (gameOp G alg p.1 *ᵥ fun a => v (p.1, a)) p.2 := by
    intro p
    simp only [mulVec, dotProduct, purOp, Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [Finset.sum_eq_single p.1]
    · simp
    · intro b _ hb; apply Finset.sum_eq_zero; intro a _; simp [Ne.symm hb]
    · simp
  have h1 : normSq (purOp G alg *ᵥ v) =
      ∑ H, normSq (gameOp G alg H *ᵥ fun a => v (H, a)) := by
    unfold normSq; rw [Fintype.sum_prod_type]; simp only [e]
  have h2 : normSq v = ∑ H, normSq (fun a => v (H, a)) := by
    unfold normSq; rw [Fintype.sum_prod_type]
  rw [h1, h2]
  apply Finset.sum_le_sum; intro H _
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq]
  have := (norm_mulVec_le (gameOp G alg H) (fun a => v (H, a))).trans
    (mul_le_mul_of_nonneg_right (hE H) (norm_nonneg _))
  rw [one_mul] at this
  exact pow_le_pow_left₀ (norm_nonneg _) this 2

lemma purOp_psd' {Ωs : OracleSpace} (G : Game Ωs) (hG : G.WF) (hs : G.kind = .search) {T : ℕ}
    {A : Type} [Fintype A] [DecidableEq A] (alg : OnlineAlg G.Pub T A) (halg : alg.WF) :
    (purOp G alg).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (purOp_herm G hG alg halg)
  intro v
  have hpsd := fun H => ((theorem_3_3 Ωs G hG T A alg halg).2.1 hs H).1
  have e : star v ⬝ᵥ (purOp G alg *ᵥ v) =
      ∑ H, star (fun a => v (H, a)) ⬝ᵥ (gameOp G alg H *ᵥ fun a => v (H, a)) := by
    simp only [dotProduct, Pi.star_apply, mulVec, purOp, Fintype.sum_prod_type, ite_mul,
      zero_mul]
    apply Finset.sum_congr rfl; intro H _; apply Finset.sum_congr rfl; intro a _
    congr 1
    rw [Finset.sum_eq_single H]
    · simp
    · intro b _ hb; apply Finset.sum_eq_zero; intro a' _; simp [Ne.symm hb]
    · simp
  rw [e]
  exact Finset.sum_nonneg fun H _ => (hpsd H).dotProduct_mulVec_nonneg _

lemma tensorId_sub {ι Z : Type} [DecidableEq Z] (X Y : Matrix ι ι ℂ) :
    tensorId Z (X - Y) = tensorId Z X - tensorId Z Y := by
  ext r c; simp [tensorId, kroneckerMap_apply, sub_mul]

lemma tensorId_one' {ι Z : Type} [DecidableEq ι] [DecidableEq Z] :
    tensorId Z (1 : Matrix ι ι ℂ) = 1 := by
  unfold tensorId; exact Matrix.one_kronecker_one

lemma tensorId_mul'' {ι Z : Type} [Fintype ι] [Fintype Z] [DecidableEq Z] (X Y : Matrix ι ι ℂ) :
    tensorId Z X * tensorId Z Y = tensorId Z (X * Y) := by
  unfold tensorId; rw [← Matrix.mul_kronecker_mul, mul_one]

lemma tensorId_herm {ι Z : Type} [DecidableEq Z] (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    (tensorId Z X).IsHermitian := by
  unfold tensorId Matrix.IsHermitian
  rw [conjTranspose_kronecker, conjTranspose_one, hX.eq]

end G4gen

section PerSalt

variable (Ω : BaseModel) (G : Game Ω.space) (K : ℕ) (hK : 0 < K) (s : Fin K)

/-- per-salt bound for an abstract operator -/
lemma per_salt_abs {A : Type} [Fintype A] [DecidableEq A]
    (M : Matrix ((Fin K → Ω.space.F) × A) ((Fin K → Ω.space.F) × A) ℂ) (hMH : M.IsHermitian)
    (hMn : opNorm M ≤ 1) (ν : ℝ) (hν : 0 ≤ ν)
    (hb : ∀ ψ0 : (Fin K → Ω.space.F) × A → ℂ, tensorId A (saltProjEq Ω K s 0) *ᵥ ψ0 = ψ0 →
      ‖expect M ψ0‖ ≤ ν * normSq ψ0)
    (srch : Prop) (hpsd : srch → M.PosSemidef) (P : ℕ)
    (ψ : (Fin K → Ω.space.F) × A → ℂ) (hunit : normSq ψ = 1)
    (hψL : ∀ a, (toLp 2 (fun H => ψ (H, a)) : EuclideanSpace ℂ _) ∈ saltedL Ω K P) :
    ‖expect M ψ‖ ≤ 1 ∧
    ‖expect M ψ‖ ≤
      ν + 2 * Real.sqrt (expect (tensorId A (saltLam Ω K s)) ψ).re +
        (expect (tensorId A (saltLam Ω K s)) ψ).re ∧
    (srch → ‖expect M ψ‖ ≤ 2 * ν + 2 * (expect (tensorId A (saltLam Ω K s)) ψ).re) := by
  obtain ⟨Pi, hPi⟩ : ∃ X, X = tensorId A (saltProjEq Ω K s 0) := ⟨_, rfl⟩
  have hPiH : Pi.IsHermitian := by rw [hPi]; exact tensorId_herm _ (saltProjEq_isHermitian Ω K s 0)
  have hPi2 : Pi * Pi = Pi := by rw [hPi, tensorId_mul'', saltProjEq_idem]
  obtain ⟨ψ0, hψ0⟩ : ∃ v, v = Pi *ᵥ ψ := ⟨_, rfl⟩
  obtain ⟨ψ1, hψ1⟩ : ∃ v, v = ψ - ψ0 := ⟨_, rfl⟩
  have hfix0 : Pi *ᵥ ψ0 = ψ0 := by rw [hψ0, mulVec_mulVec, hPi2]
  have hdec : ψ = ψ0 + ψ1 := by rw [hψ1]; abel
  have hswap : ∀ v w, star (Pi *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (Pi *ᵥ w) := by
    intro v w; rw [star_mulVec, ← dotProduct_mulVec, hPiH.eq]
  have h00 : star ψ0 ⬝ᵥ ψ0 = star ψ ⬝ᵥ ψ0 := by
    rw [hψ0, hswap, mulVec_mulVec, hPi2]
  have h0ψ : star ψ0 ⬝ᵥ ψ = star ψ ⬝ᵥ ψ0 := by rw [hψ0, hswap]
  have h11 : star ψ1 ⬝ᵥ ψ1 = star ψ ⬝ᵥ ψ - star ψ ⬝ᵥ ψ0 := by
    rw [hψ1, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, h00, h0ψ]; ring
  have hψre : (star ψ ⬝ᵥ ψ).re = 1 := by rw [← normSq_cast_eq', hunit]
  have hn0 : normSq ψ0 = (star ψ ⬝ᵥ ψ0).re := by rw [normSq_cast_eq' ψ0, h00]
  have hn1 : normSq ψ1 = 1 - (star ψ ⬝ᵥ ψ0).re := by
    rw [normSq_cast_eq' ψ1, h11, Complex.sub_re, hψre]
  -- Eq. (12)
  set Ls := (expect (tensorId A (saltLam Ω K s)) ψ).re with hLs
  have h12 := eq12 Ω K P ψ hψL s
  have hn1L : normSq ψ1 ≤ Ls := by
    rw [tensorId_sub, tensorId_sub, tensorId_one', ← hPi] at h12
    have e : expect (tensorId A (saltLam Ω K s) - (1 - Pi)) ψ =
        expect (tensorId A (saltLam Ω K s)) ψ - (star ψ ⬝ᵥ ψ - star ψ ⬝ᵥ ψ0) := by
      unfold expect; rw [sub_mulVec, sub_mulVec, one_mulVec, dotProduct_sub, dotProduct_sub, hψ0]
    rw [e, Complex.sub_re, Complex.sub_re, hψre] at h12
    rw [hn1]; linarith
  have hn0le : normSq ψ0 ≤ 1 := by
    have := normSq_nonneg' ψ1; rw [hn1] at this; rw [hn0]; linarith
  have hL0 : 0 ≤ Ls := le_trans (normSq_nonneg' ψ1) hn1L
  -- the uniform bound on the zero-size part
  have hb0 : ‖expect M ψ0‖ ≤ ν * normSq ψ0 := hb ψ0 (by rw [← hPi]; exact hfix0)
  -- norms as Euclidean norms
  have e0 : ‖(toLp 2 ψ0 : EuclideanSpace ℂ _)‖ ^ 2 = normSq ψ0 := (normSq_eq_norm_sq ψ0).symm
  have e1 : ‖(toLp 2 ψ1 : EuclideanSpace ℂ _)‖ ^ 2 = normSq ψ1 := (normSq_eq_norm_sq ψ1).symm
  have eψ : ‖(toLp 2 ψ : EuclideanSpace ℂ _)‖ ^ 2 = 1 := by rw [← normSq_eq_norm_sq, hunit]
  have hnr0 : ‖(toLp 2 ψ0 : EuclideanSpace ℂ _)‖ ≤ 1 := by
    have := norm_nonneg (toLp 2 ψ0 : EuclideanSpace ℂ _); nlinarith
  have hnr1 : ‖(toLp 2 ψ1 : EuclideanSpace ℂ _)‖ ≤ Real.sqrt Ls := by
    rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (by rw [e1]; exact hn1L)
  have hnψ : ‖(toLp 2 ψ : EuclideanSpace ℂ _)‖ = 1 := by
    have := norm_nonneg (toLp 2 ψ : EuclideanSpace ℂ _)
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have := expect_norm_le M ψ
    rw [hunit] at this
    nlinarith
  · -- decision-type bound
    have hexp : expect M ψ = expect M ψ0 + star ψ0 ⬝ᵥ (M *ᵥ ψ1) + star ψ1 ⬝ᵥ (M *ᵥ ψ0) +
        expect M ψ1 := by
      unfold expect; rw [hdec]
      simp only [star_add, mulVec_add, add_dotProduct, dotProduct_add]
      ring
    have b1 := bil_le M hMn ψ0 ψ1
    have b2 := bil_le M hMn ψ1 ψ0
    have b3 : ‖expect M ψ1‖ ≤ normSq ψ1 := by
      have := expect_norm_le M ψ1
      nlinarith [normSq_nonneg' ψ1]
    rw [hexp]
    calc _ ≤ ‖expect M ψ0‖ + ‖star ψ0 ⬝ᵥ (M *ᵥ ψ1)‖ + ‖star ψ1 ⬝ᵥ (M *ᵥ ψ0)‖ +
          ‖expect M ψ1‖ := by
          have := norm_add_le (expect M ψ0 + star ψ0 ⬝ᵥ (M *ᵥ ψ1) + star ψ1 ⬝ᵥ (M *ᵥ ψ0))
            (expect M ψ1)
          have := norm_add_le (expect M ψ0 + star ψ0 ⬝ᵥ (M *ᵥ ψ1)) (star ψ1 ⬝ᵥ (M *ᵥ ψ0))
          have := norm_add_le (expect M ψ0) (star ψ0 ⬝ᵥ (M *ᵥ ψ1))
          linarith
      _ ≤ ν * normSq ψ0 + 2 * (‖(toLp 2 ψ0 : EuclideanSpace ℂ _)‖ *
            ‖(toLp 2 ψ1 : EuclideanSpace ℂ _)‖) + normSq ψ1 := by
          rw [mul_comm ‖(toLp 2 ψ1 : EuclideanSpace ℂ _)‖] at b2
          linarith
      _ ≤ ν + 2 * Real.sqrt Ls + Ls := by
          have h1 : ν * normSq ψ0 ≤ ν := by nlinarith [normSq_nonneg' ψ0]
          have h2 : ‖(toLp 2 ψ0 : EuclideanSpace ℂ _)‖ * ‖(toLp 2 ψ1 : EuclideanSpace ℂ _)‖ ≤
              1 * Real.sqrt Ls :=
            mul_le_mul hnr0 hnr1 (norm_nonneg _) zero_le_one
          linarith
  · -- search bound via positivity
    intro hs
    have hMpsd : M.PosSemidef := hpsd hs
    have hpos : ∀ v, 0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re := fun v =>
      (Complex.nonneg_iff.mp (hMpsd.dotProduct_mulVec_nonneg v)).1
    have hreal : ‖expect M ψ‖ = (expect M ψ).re := by
      have h0 := Complex.nonneg_iff.mp (hMpsd.dotProduct_mulVec_nonneg ψ)
      have hz : expect M ψ = (((expect M ψ).re : ℝ) : ℂ) := by
        apply Complex.ext
        · simp
        · simp only [Complex.ofReal_im]; unfold expect; exact h0.2.symm
      rw [hz, Complex.norm_real, Real.norm_of_nonneg (by unfold expect; exact h0.1)]
      simp
    have hexp : star (ψ0 + ψ1) ⬝ᵥ (M *ᵥ (ψ0 + ψ1)) + star (ψ0 - ψ1) ⬝ᵥ (M *ᵥ (ψ0 - ψ1)) =
        2 * (star ψ0 ⬝ᵥ (M *ᵥ ψ0)) + 2 * (star ψ1 ⬝ᵥ (M *ᵥ ψ1)) := by
      simp only [star_add, star_sub, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct,
        dotProduct_add, dotProduct_sub]
      ring
    have h1 := congrArg Complex.re hexp
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero] at h1
    have h2 := hpos (ψ0 - ψ1)
    have b0 : (star ψ0 ⬝ᵥ (M *ᵥ ψ0)).re ≤ ν * normSq ψ0 :=
      (Complex.re_le_norm _).trans hb0
    have b1 : (star ψ1 ⬝ᵥ (M *ᵥ ψ1)).re ≤ normSq ψ1 := by
      have h1 := expect_norm_le M ψ1
      have h2 := Complex.re_le_norm (expect M ψ1)
      have h3 : opNorm M * normSq ψ1 ≤ normSq ψ1 := by nlinarith [normSq_nonneg' ψ1]
      have h4 : (star ψ1 ⬝ᵥ (M *ᵥ ψ1)).re = (expect M ψ1).re := rfl
      linarith
    rw [hreal]
    unfold expect
    rw [hdec]
    have h3 : ν * normSq ψ0 ≤ ν := by nlinarith [normSq_nonneg' ψ0]
    linarith

lemma per_salt (hG : G.WF) (T : ℕ) (ν : ℝ) (hU : IsUniformBound G T ν) {A : Type} [Fintype A]
    [DecidableEq A] (alg : OnlineAlg (SaltPub G K) T A) (halg : alg.WF) (P : ℕ)
    (ψ : (Fin K → Ω.space.F) × A → ℂ) (hunit : normSq ψ = 1)
    (hψL : ∀ a, (toLp 2 (fun H => ψ (H, a)) : EuclideanSpace ℂ _) ∈ saltedL Ω K P) :
    ‖expect (purOp (saltedFixed G K hK s) alg) ψ‖ ≤ 1 ∧
    ‖expect (purOp (saltedFixed G K hK s) alg) ψ‖ ≤
      ν + 2 * Real.sqrt (expect (tensorId A (saltLam Ω K s)) ψ).re +
        (expect (tensorId A (saltLam Ω K s)) ψ).re ∧
    (G.kind = .search → ‖expect (purOp (saltedFixed G K hK s) alg) ψ‖ ≤
      2 * ν + 2 * (expect (tensorId A (saltLam Ω K s)) ψ).re) := by
  have hGs := saltedFixed_WF G K hK hG s
  exact per_salt_abs Ω K s (purOp (saltedFixed G K hK s) alg) (purOp_herm _ hGs alg halg)
    (purOp_opNorm_le _ hGs alg halg) ν (ub_nonneg G hG T ν hU)
    (fun ψ0 h => psi0_bound Ω G K hK s hG T ν hU alg halg ψ0 h) (G.kind = .search)
    (fun hs => purOp_psd' _ hGs hs alg halg) P ψ hunit hψL

end PerSalt

end CY

namespace CY

open CX

lemma eigen_reduce (Ω : BaseModel) (G : Game Ω.space) (hG : G.WF) (T : ℕ) (K : ℕ) (hK : 0 < K)
    {A : Type} [Fintype A] [DecidableEq A] (alg : OnlineAlg (SaltPub G K) T A) (halg : alg.WF)
    (P : ℕ) (B : ℝ) (hbnd0 : 0 ≤ B)
    (hB : ∀ ψ : (Fin K → Ω.space.F) × A → ℂ, normSq ψ = 1 →
      (∀ a, (toLp 2 (fun H => ψ (H, a)) : EuclideanSpace ℂ _) ∈ saltedL Ω K P) →
      ‖expect (avgSaltOp G K hK alg) ψ‖ ≤ B) :
    sizeNorm (saltedProjLe Ω K P) (avgSaltOp G K hK alg) ≤ B := by
  have hGs := saltedGame_WF G K hK hG
  have hMeq : purOp (saltedGame G K hK) alg = avgSaltOp G K hK alg := purOp_unif G K hK alg
  have hMH : (avgSaltOp G K hK alg).IsHermitian := by
    rw [← hMeq]
    exact purOp_herm (saltedGame G K hK) hGs alg halg
  set M := avgSaltOp G K hK alg with hM
  set PP := tensorId A (saltedProjLe Ω K P) with hPP
  have hPPH : PP.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hPP, tensorId, conjTranspose_kronecker, conjTranspose_one, saltedProjLe,
      (projMat_isHermitian' _).eq]
  set Y := PP * M * PP with hY
  have hYH : Y.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hY, conjTranspose_mul, conjTranspose_mul, hPPH.eq, hMH.eq, Matrix.mul_assoc]
  rcases isEmpty_or_nonempty A with hA | hA
  · have h0 : sizeNorm (saltedProjLe Ω K P) M ≤ 0 := by
      apply opNorm_le_of _ 0 le_rfl
      intro v; simp [normSq]
    linarith
  · have : Nonempty ((Fin K → Ω.space.F) × A) := inferInstance
    obtain ⟨ψ, l, hψ1, hYψ, hle⟩ := exists_top_eig Y hYH
    by_cases hl : l = 0
    · have : sizeNorm (saltedProjLe Ω K P) M ≤ 0 := by
        have h' : opNorm Y ≤ |l| := hle
        rw [hl, abs_zero] at h'; exact h'
      linarith
    · have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast hl
      have hψeq : ψ = (l : ℂ)⁻¹ • (PP *ᵥ (M *ᵥ (PP *ᵥ ψ))) := by
        rw [mulVec_mulVec, mulVec_mulVec, ← hY, hYψ, smul_smul, inv_mul_cancel₀ hlc, one_smul]
      have hψL : ∀ a, (toLp 2 (fun H => ψ (H, a)) : EuclideanSpace ℂ _) ∈ saltedL Ω K P := by
        intro a
        have hslice : (toLp 2 (fun H => ψ (H, a)) : EuclideanSpace ℂ (Fin K → Ω.space.F)) =
            (l : ℂ)⁻¹ • (saltedL Ω K P).starProjection
              (toLp 2 (fun H => (M *ᵥ (PP *ᵥ ψ)) (H, a))) := by
          conv_lhs => rw [hψeq]
          ext H
          simp only [PiLp.toLp_apply, Pi.smul_apply, smul_eq_mul, PiLp.smul_apply]
          rw [hPP, tensorId_mulVec_apply, saltedProjLe, projMat_mulVec]
        rw [hslice]
        exact Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)
      have hPPψ : PP *ᵥ ψ = ψ := (fix_iff _ ψ).mpr hψL
      have hval : |l| = ‖expect M ψ‖ := by
        rw [← expect_sandwich PP M hPPH ψ hPPψ]
        unfold expect
        rw [← hY, hYψ, dotProduct_smul, ← normSq_cast_eq, hψ1]
        simp
      have hval : |l| = ‖expect M ψ‖ := by
        rw [← expect_sandwich PP M hPPH ψ hPPψ]
        unfold expect
        rw [← hY, hYψ, dotProduct_smul, ← normSq_cast_eq, hψ1]
        simp
      calc sizeNorm (saltedProjLe Ω K P) M = opNorm Y := rfl
        _ ≤ |l| := hle
        _ = ‖expect M ψ‖ := hval
        _ ≤ B := hB ψ hψ1 hψL

end CY

namespace CY

open CX

lemma avg_bounds (Ω : BaseModel) (G : Game Ω.space) (hG : G.WF) (T : ℕ) (ν : ℝ)
    (hU : IsUniformBound G T ν) (K : ℕ) (hK : 0 < K) {A : Type} [Fintype A] [DecidableEq A]
    (alg : OnlineAlg (SaltPub G K) T A) (halg : alg.WF) (P : ℕ)
    (ψ : (Fin K → Ω.space.F) × A → ℂ) (hψ1 : normSq ψ = 1)
    (hψL : ∀ a, (toLp 2 (fun H => ψ (H, a)) : EuclideanSpace ℂ _) ∈ saltedL Ω K P) :
    ‖expect (avgSaltOp G K hK alg) ψ‖ ≤ 1 ∧
    ‖expect (avgSaltOp G K hK alg) ψ‖ ≤ ν + 2 * Real.sqrt ((P : ℝ) / K) + (P : ℝ) / K ∧
    (G.kind = .search →
      ‖expect (avgSaltOp G K hK alg) ψ‖ ≤ 2 * ν + 2 * ((P : ℝ) / K)) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hν := ub_nonneg G hG T ν hU
  have hsplit : expect (avgSaltOp G K hK alg) ψ =
      (1 / (K : ℂ)) * ∑ s, expect (purOp (saltedFixed G K hK s) alg) ψ :=
    expect_avg (1 / (K : ℂ)) (fun s => purOp (saltedFixed G K hK s) alg) ψ
  set Ls : Fin K → ℝ := fun s => (expect (tensorId A (saltLam Ω K s)) ψ).re with hLs
  have hps := fun s => per_salt Ω G K hK s hG T ν hU alg halg P ψ hψ1 hψL
  have hL0 : ∀ s, 0 ≤ Ls s := fun s => Ls_nonneg Ω K P ψ hψL s
  have hLsum : ∑ s, Ls s ≤ P := by
    have := eq11 Ω K P ψ hψL
    rw [hψ1, mul_one] at this
    exact this
  have hS0 : 0 ≤ ∑ s, Ls s := Finset.sum_nonneg fun s _ => hL0 s
  have hnorm : ‖expect (avgSaltOp G K hK alg) ψ‖ ≤
      (1 / (K : ℝ)) * ∑ s, ‖expect (purOp (saltedFixed G K hK s) alg) ψ‖ := by
    rw [hsplit, norm_mul]
    have : ‖(1 / (K : ℂ))‖ = 1 / (K : ℝ) := by rw [norm_div, norm_one, Complex.norm_natCast]
    rw [this]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  have hKK : (1 / (K : ℝ)) * (K : ℝ) = 1 := by field_simp
  refine ⟨?_, ?_, ?_⟩
  · calc _ ≤ (1 / (K : ℝ)) * ∑ s, ‖expect (purOp (saltedFixed G K hK s) alg) ψ‖ := hnorm
      _ ≤ (1 / (K : ℝ)) * ∑ _s : Fin K, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => (hps s).1) (by positivity)
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hKK]
  · have hcs : ∑ s, Real.sqrt (Ls s) ≤ Real.sqrt K * Real.sqrt (∑ s, Ls s) := by
      calc ∑ s, Real.sqrt (Ls s) = ∑ s, 1 * Real.sqrt (Ls s) := by simp
        _ ≤ Real.sqrt (∑ _s : Fin K, (1 : ℝ) ^ 2) * Real.sqrt (∑ s, Real.sqrt (Ls s) ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt _ _ _
        _ = Real.sqrt K * Real.sqrt (∑ s, Ls s) := by
            congr 1
            · simp
            · congr 1; apply Finset.sum_congr rfl; intro s _; exact Real.sq_sqrt (hL0 s)
    have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hKr
    have hKs : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt hKr.le
    have hsq : (1 / (K : ℝ)) * ∑ s, Real.sqrt (Ls s) ≤ Real.sqrt ((P : ℝ) / K) := by
      calc (1 / (K : ℝ)) * ∑ s, Real.sqrt (Ls s) ≤
            (1 / (K : ℝ)) * (Real.sqrt K * Real.sqrt (∑ s, Ls s)) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = Real.sqrt (∑ s, Ls s) / Real.sqrt K := by
            rw [eq_div_iff hsK.ne']
            calc 1 / (K : ℝ) * (Real.sqrt K * Real.sqrt (∑ s, Ls s)) * Real.sqrt K
                = 1 / (K : ℝ) * (Real.sqrt K * Real.sqrt K) * Real.sqrt (∑ s, Ls s) := by ring
              _ = 1 / (K : ℝ) * K * Real.sqrt (∑ s, Ls s) := by rw [hKs]
              _ = Real.sqrt (∑ s, Ls s) := by rw [hKK, one_mul]
        _ ≤ Real.sqrt (P : ℝ) / Real.sqrt K :=
            div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hLsum) hsK.le
        _ = Real.sqrt ((P : ℝ) / K) := (Real.sqrt_div' _ hKr.le).symm
    have hlin : (1 / (K : ℝ)) * ∑ s, Ls s ≤ (P : ℝ) / K := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hLsum hKr.le
    calc _ ≤ (1 / (K : ℝ)) * ∑ s, ‖expect (purOp (saltedFixed G K hK s) alg) ψ‖ := hnorm
      _ ≤ (1 / (K : ℝ)) * ∑ s, (ν + 2 * Real.sqrt (Ls s) + Ls s) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => (hps s).2.1) (by positivity)
      _ = ν + 2 * ((1 / (K : ℝ)) * ∑ s, Real.sqrt (Ls s)) + (1 / (K : ℝ)) * ∑ s, Ls s := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          have : (1 / (K : ℝ)) * ((K : ℝ) * ν) = ν := by rw [← mul_assoc, hKK, one_mul]
          rw [mul_add, mul_add, this]; ring
      _ ≤ _ := by linarith
  · intro hs
    have hlin : (1 / (K : ℝ)) * ∑ s, Ls s ≤ (P : ℝ) / K := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hLsum hKr.le
    calc _ ≤ (1 / (K : ℝ)) * ∑ s, ‖expect (purOp (saltedFixed G K hK s) alg) ψ‖ := hnorm
      _ ≤ (1 / (K : ℝ)) * ∑ s, (2 * ν + 2 * Ls s) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => (hps s).2.2 hs) (by positivity)
      _ = 2 * ν + 2 * ((1 / (K : ℝ)) * ∑ s, Ls s) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          have : (1 / (K : ℝ)) * ((K : ℝ) * (2 * ν)) = 2 * ν := by rw [← mul_assoc, hKK, one_mul]
          rw [mul_add, this]; ring
      _ ≤ _ := by linarith

end CY

/-- Theorem 4.2 (arXiv:2609.37467v1, p. 21). -/
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : BaseModel) (G : Game Ω.space), G.WF →
      ∀ (T S K : ℕ) (hK : 0 < K) (ν ε : ℝ),
        (G.kind = .search → IsUniformBound G T ν →
          advQAI (saltedGame G K hK) S T ≤ C * (ν + (S * G.r T : ℝ) / K)) ∧
        (G.kind = .decision → IsUniformBound G T ε →
          advQAI (saltedGame G K hK) S T ≤ C * (ε + Real.sqrt ((S * G.r T : ℝ) / K))) := by
  refine ⟨3 * Real.sqrt 2, by positivity, ?_⟩
  intro Ω G hG T S K hK ν ε
  have h1 := corollary_3_6_salted Ω G hG K hK S T
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hcast : ((2 * S * (G.TS + T + G.TV) : ℕ) : ℝ) = (S * G.r T : ℝ) := by
    simp only [Game.r]; push_cast; ring
  set x : ℝ := (S * G.r T : ℝ) / K with hx
  have hx0 : 0 ≤ x := by positivity
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  refine ⟨fun hs hU => ?_, fun hd hU => ?_⟩
  · have hν := CY.ub_nonneg G hG T ν hU
    have h2 : saltedOpSup Ω G K hK (2 * S * (G.TS + T + G.TV)) T ≤ 2 * ν + 2 * x := by
      apply Real.sSup_le
      · rintro y ⟨A, _, _, alg, halg, rfl⟩
        apply CY.eigen_reduce Ω G hG T K hK alg halg _ _ (by positivity)
        intro ψ hψ1 hψL
        have := (CY.avg_bounds Ω G hG T ν hU K hK alg halg _ ψ hψ1 hψL).2.2 hs
        rwa [hcast] at this
      · positivity
    calc _ ≤ _ := h1
      _ ≤ Real.sqrt 2 * (2 * ν + 2 * x) := mul_le_mul_of_nonneg_left h2 hs2
      _ ≤ 3 * Real.sqrt 2 * (ν + x) := by nlinarith
  · have hε := CY.ub_nonneg G hG T ε hU
    have h2 : saltedOpSup Ω G K hK (2 * S * (G.TS + T + G.TV)) T ≤
        min 1 (ε + 2 * Real.sqrt x + x) := by
      apply Real.sSup_le
      · rintro y ⟨A, _, _, alg, halg, rfl⟩
        apply CY.eigen_reduce Ω G hG T K hK alg halg _ _ (by positivity)
        intro ψ hψ1 hψL
        have hb := CY.avg_bounds Ω G hG T ε hU K hK alg halg _ ψ hψ1 hψL
        rw [hcast] at hb
        exact le_min hb.1 hb.2.1
      · positivity
    have hsx : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
    calc _ ≤ _ := h1
      _ ≤ Real.sqrt 2 * min 1 (ε + 2 * Real.sqrt x + x) := mul_le_mul_of_nonneg_left h2 hs2
      _ ≤ 3 * Real.sqrt 2 * (ε + Real.sqrt x) := by
          rcases le_or_gt x 1 with hx1 | hx1
          · have hxs : x ≤ Real.sqrt x := by
              have h := Real.sq_sqrt hx0
              have hs1 : Real.sqrt x ≤ 1 := Real.sqrt_le_one.mpr hx1
              nlinarith
            have := min_le_right (1 : ℝ) (ε + 2 * Real.sqrt x + x)
            have h3 : Real.sqrt 2 * min 1 (ε + 2 * Real.sqrt x + x) ≤
                Real.sqrt 2 * (ε + 2 * Real.sqrt x + x) := mul_le_mul_of_nonneg_left this hs2
            nlinarith
          · have hs1 : 1 ≤ Real.sqrt x := by
              rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hx1.le
            have := min_le_left (1 : ℝ) (ε + 2 * Real.sqrt x + x)
            have h3 : Real.sqrt 2 * min 1 (ε + 2 * Real.sqrt x + x) ≤ Real.sqrt 2 * 1 :=
              mul_le_mul_of_nonneg_left this hs2
            nlinarith
