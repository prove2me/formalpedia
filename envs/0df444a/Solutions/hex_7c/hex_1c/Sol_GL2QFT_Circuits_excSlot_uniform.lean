-- Prove2me | solution 1 for GL2QFT.Circuits.excSlot_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T02:56:37.363596+00:00
-- url     : https://prove2.me/submissions/eba38bbb-4431-484e-aee8-e54c123b109c

import Theorems.hex_3f.hex_fb.Thm_GL2QFT_Circuits_excNormal_preparation
import Theorems.hex_d7.hex_aa.Thm_GL2QFT_Circuits_zeroWordPhase_uniform
import Theorems.hex_05.hex_4a.Thm_GL2QFT_Circuits_fieldWidths_poly
import Theorems.hex_0b.hex_5c.Thm_GL2QFT_Circuits_uniformlyImplementsOn_frame
import Theorems.hex_40.hex_42.Thm_GL2QFT_Circuits_uniformlyImplementsOn_restrict
import Theorems.hex_db.hex_0e.Thm_GL2QFT_Circuits_uniformlyImplementsOn_seq
import Theorems.hex_dd.hex_12.Thm_GL2QFT_Circuits_uniformlyImplementsOn_eq
import Theorems.hex_40.hex_8f.Thm_GL2QFT_Circuits_uniformlyImplementsOn_adjoint

-- Code injectivity and matrix norm facts adapt prior verified GL2QFT circuit proofs.
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.FieldData GL2QFT.Circuits.Exceptional
  QAlgorithms QAlgorithms.Complexity
open scoped Matrix ComplexConjugate
namespace ExceptionalConjugation

lemma norm_mulVec_le_of_iso {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (Φ : Matrix Y X ℂ) (hiso : Φ.conjTranspose * Φ = 1) (ψ : EuclideanSpace ℂ X) :
    ‖WithLp.toLp 2 (Φ.mulVec (WithLp.ofLp ψ))‖ ≤ ‖ψ‖ := by
  have hsq : ‖WithLp.toLp 2 (Φ.mulVec (WithLp.ofLp ψ))‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := by
      intro z
      rw [RCLike.star_def, mul_comm, Complex.mul_conj]
      norm_cast
      exact (Complex.normSq_eq_norm_sq z).symm
    have h_lhs : (∑ i : Y, ‖(WithLp.toLp 2 (Φ.mulVec (WithLp.ofLp ψ))) i‖ ^ 2) =
        ∑ i : Y, (star ((Φ.mulVec (WithLp.ofLp ψ)) i) * (Φ.mulVec (WithLp.ofLp ψ)) i).re :=
      Finset.sum_congr rfl fun i _ => hnorm _
    have h_rhs : (∑ j : X, ‖ψ j‖ ^ 2) = ∑ j : X, (star (ψ j) * ψ j).re :=
      Finset.sum_congr rfl fun j _ => hnorm _
    rw [h_lhs, h_rhs]
    have hsum : (∑ i : Y, star ((Φ.mulVec (WithLp.ofLp ψ)) i) * (Φ.mulVec (WithLp.ofLp ψ)) i) =
        ∑ j : X, star (ψ j) * ψ j := by
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ x : X, ∑ y : Y, ∑ z : X, star (ψ z) * star (Φ y z) * (Φ y x * ψ x)
          = ∑ x : X, ∑ z : X, (∑ y : Y, star (Φ y z) * Φ y x) * (star (ψ z) * ψ x) := by
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro z _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro y _
            ring
        _ = ∑ x : X, ∑ z : X, (if z = x then (1 : ℂ) else 0) * (star (ψ z) * ψ x) := by
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro z _
            have hm : (∑ y : Y, star (Φ y z) * Φ y x) = if z = x then 1 else 0 := by
              have h := congrFun (congrFun hiso z) x
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
            rw [hm]
        _ = ∑ x : X, star (ψ x) * ψ x := by
            apply Finset.sum_congr rfl; intro x _
            simp
    have hre := congrArg Complex.re hsum
    simpa [Complex.re_sum] using hre
  exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq.le

lemma slot_unique (D : FieldData) (γ α β : D.Lab) (ha : 2*α=γ) (hb : 2*β=γ)
    (hslot : slot D α = slot D β) : α=β := by
  let n := D.q-1
  have hn : 0 < n := by dsimp [n]; have := D.one_lt_q; omega
  have hval (α : D.Lab) (h : 2*α=γ) : (2*α.val)%n=γ.val := by
    have hv : ((2*α.val : ℕ) : D.Lab) = γ := by push_cast; simpa using h
    simpa only [ZMod.val_natCast] using congrArg ZMod.val hv
  have hx := hval α ha
  have hy := hval β hb
  have hltx : α.val < n := ZMod.val_lt _
  have hlty : β.val < n := ZMod.val_lt _
  change decide (n ≤ 2*α.val) = decide (n ≤ 2*β.val) at hslot
  have he : n ≤ 2*α.val ↔ n ≤ 2*β.val := by by_cases hx : n ≤ 2*α.val <;> by_cases hy : n ≤ 2*β.val <;> simp_all <;> omega
  apply ZMod.val_injective
  by_cases hax : n ≤ 2*α.val
  · have hay := he.mp hax
    rw [Nat.mod_eq_sub_mod hax,Nat.mod_eq_of_lt (by omega)] at hx
    rw [Nat.mod_eq_sub_mod hay,Nat.mod_eq_of_lt (by omega)] at hy
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hx
    rw [Nat.mod_eq_of_lt (by omega)] at hy
    omega

lemma root_cases (D : FieldData) (γ : D.Lab) (b : Bool) :
    roots D γ b = ∅ ∨ ∃ α : D.Lab, roots D γ b = {α} ∧ 2*α=γ ∧ slot D α=b := by
  by_cases he : (roots D γ b).Nonempty
  · obtain ⟨α,ha⟩ := he
    have hp : 2*α=γ ∧ slot D α=b := (Finset.mem_filter.mp ha).2
    right; refine ⟨α,?_,hp⟩
    ext β; simp only [Finset.mem_singleton]
    constructor
    · intro hb; have h := (Finset.mem_filter.mp hb).2
      exact slot_unique D γ β α h.1 hp.1 (h.2.trans hp.2.symm)
    · rintro rfl; exact ha
  · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp he)

lemma block_mul {A X : Type} [Fintype A] [Fintype X] [DecidableEq A]
    (F G : A → Matrix X X ℂ) :
    subMat F * subMat G = subMat (fun a => F a * G a) := by
  classical
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single b]
  · by_cases h : a=b
    · subst b; simp [subMat,Matrix.mul_apply]
    · simp [subMat,h]
  · intro c _ hc; simp [subMat,hc]
  · simp

lemma block_star {A X : Type} [DecidableEq A] (F : A → Matrix X X ℂ) :
    (subMat F)ᴴ = subMat (fun a => (F a)ᴴ) := by
  ext ⟨a,i⟩ ⟨b,j⟩; by_cases h : a=b
  · subst b; simp [subMat,Matrix.conjTranspose_apply]
  · simp [subMat,Matrix.conjTranspose_apply,h,Ne.symm h]

lemma block_one {A X : Type} [DecidableEq A] [DecidableEq X] :
    subMat (fun _ : A => (1 : Matrix X X ℂ)) = 1 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : a=b
  · subst b; simp [subMat,Matrix.one_apply]
  · simp [subMat,Matrix.one_apply,h]

lemma four_le_labW (D : FieldData) (hq : 2 < D.q) : 4 ≤ D.labW := by
  by_contra h
  have hle : D.labW ≤ 3 := by omega
  have hpow : D.q ^ 2 ≤ 2 ^ 3 := (Nat.clog_le_iff_le_pow (by decide)).mp hle
  nlinarith

lemma q_sq_le_two_pow_labW (D : FieldData) : D.q ^ 2 ≤ 2 ^ D.labW :=
  (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl

lemma packNat_inj {m W : ℕ} {v₁ v₂ : Fin m → ℕ}
    (h₁ : ∀ j, v₁ j < 2 ^ W) (h₂ : ∀ j, v₂ j < 2 ^ W)
    (heq : packNat m W v₁ = packNat m W v₂) : v₁ = v₂ := by
  funext j
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < W
  · have hW : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
    have hidx : j.val * W + k < m * W := by
      have hj : j.val + 1 ≤ m := j.isLt
      calc j.val * W + k < j.val * W + W := Nat.add_lt_add_left hk _
        _ = (j.val + 1) * W := by ring
        _ ≤ m * W := Nat.mul_le_mul_right W hj
    have hbit := congrFun heq ⟨j.val * W + k, hidx⟩
    simp only [packNat] at hbit
    have hdiv : (j.val * W + k) / W = j.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hk, zero_add]
    have hmod : (j.val * W + k) % W = k := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk]
    simpa [hdiv, hmod] using hbit
  · have hk1 : 2 ^ W ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1' : v₁ j < 2 ^ k := lt_of_lt_of_le (h₁ j) hk1
    have h2' : v₂ j < 2 ^ k := lt_of_lt_of_le (h₂ j) hk1
    rw [Nat.testBit_lt_two_pow h1', Nat.testBit_lt_two_pow h2']

lemma irrFields_inj (D : FieldData) (hq : 2 < D.q) : Function.Injective D.irrFields := by
  haveI : NeZero (D.q - 1) := ⟨by omega⟩
  have h1_lt_sq : 1 < D.q ^ 2 := by nlinarith
  haveI : NeZero (D.q ^ 2 - 1) := ⟨by omega⟩
  intro μ₁ μ₂ heq
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  have h2 := congrFun heq 2
  cases μ₁ with
  | inl α₁ =>
    cases μ₂ with
    | inl α₂ => exact congrArg Sum.inl (ZMod.val_injective _ (by simpa [FieldData.irrFields] using h1))
    | inr μ₂' =>
      cases μ₂' with
      | inl _ => simp [FieldData.irrFields] at h0
      | inr μ₂'' => cases μ₂'' <;> simp [FieldData.irrFields] at h0
  | inr μ₁' =>
    cases μ₁' with
    | inl α₁ =>
      cases μ₂ with
      | inl _ => simp [FieldData.irrFields] at h0
      | inr μ₂' =>
        cases μ₂' with
        | inl α₂ => exact congrArg (fun a => Sum.inr (Sum.inl a)) (ZMod.val_injective _ (by simpa [FieldData.irrFields] using h1))
        | inr μ₂'' => cases μ₂'' <;> simp [FieldData.irrFields] at h0
    | inr μ₁'' =>
      cases μ₁'' with
      | inl ab₁ =>
        cases μ₂ with
        | inl _ => simp [FieldData.irrFields] at h0
        | inr μ₂' =>
          cases μ₂' with
          | inl _ => simp [FieldData.irrFields] at h0
          | inr μ₂'' =>
            cases μ₂'' with
            | inl ab₂ =>
              have ha := ZMod.val_injective _ (by simpa [FieldData.irrFields] using h1)
              have hb := ZMod.val_injective _ (by simpa [FieldData.irrFields] using h2)
              have hp : ab₁.1 = ab₂.1 := Prod.ext ha hb
              exact congrArg (fun p => Sum.inr (Sum.inr (Sum.inl p))) (Subtype.ext hp)
            | inr _ => simp [FieldData.irrFields] at h0
      | inr k₁ =>
        cases μ₂ with
        | inl _ => simp [FieldData.irrFields] at h0
        | inr μ₂' =>
          cases μ₂' with
          | inl _ => simp [FieldData.irrFields] at h0
          | inr μ₂'' =>
            cases μ₂'' with
            | inl _ => simp [FieldData.irrFields] at h0
            | inr k₂ =>
              have hk := ZMod.val_injective _ (by simpa [FieldData.irrFields] using h1)
              exact congrArg (fun k => Sum.inr (Sum.inr (Sum.inr k))) (Subtype.ext hk)

lemma irrFields_lt (D : FieldData) (hq : 2 < D.q) (μ : D.Irr) (i : Fin 3) :
    D.irrFields μ i < 2 ^ D.labW := by
  haveI : NeZero (D.q - 1) := ⟨by omega⟩
  have h1_lt_sq : 1 < D.q ^ 2 := by nlinarith
  haveI : NeZero (D.q ^ 2 - 1) := ⟨by omega⟩
  have hq_le_sq : D.q ≤ D.q ^ 2 := Nat.le_self_pow (by decide) D.q
  have hq_sq_lt : D.q - 1 < D.q ^ 2 := by omega
  have hq2_lt : D.q ^ 2 - 1 < D.q ^ 2 := by omega
  have hpow : D.q ^ 2 ≤ 2 ^ D.labW := q_sq_le_two_pow_labW D
  have hlab_lt : ∀ α : D.Lab, α.val < 2 ^ D.labW := fun α =>
    lt_of_lt_of_le (lt_trans (ZMod.val_lt α) hq_sq_lt) hpow
  have hlab2_lt : ∀ k : D.Lab2, k.val < 2 ^ D.labW := fun k =>
    lt_of_lt_of_le (lt_trans (ZMod.val_lt k) hq2_lt) hpow
  have h4 : 4 ≤ D.labW := four_le_labW D hq
  have h3_lt : 3 < 2 ^ D.labW := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) h4)
  cases μ with
  | inl α => fin_cases i <;> simp [FieldData.irrFields] <;> first | omega | exact hlab_lt _
  | inr μ' =>
    cases μ' with
    | inl α => fin_cases i <;> simp [FieldData.irrFields] <;> first | omega | exact hlab_lt _
    | inr μ'' =>
      cases μ'' with
      | inl ab => fin_cases i <;> simp [FieldData.irrFields] <;> first | omega | exact hlab_lt _
      | inr k => fin_cases i <;> simp [FieldData.irrFields] <;> first | omega | exact hlab2_lt _

lemma gammaIrrCode_inj (D : FieldData) (hq : 2 < D.q) : Function.Injective D.gammaIrrCode := by
  haveI : NeZero (D.q - 1) := ⟨by omega⟩
  have hq_le_sq : D.q ≤ D.q ^ 2 := Nat.le_self_pow (by decide) D.q
  have hq_sq_lt : D.q - 1 < D.q ^ 2 := by omega
  have hpow : D.q ^ 2 ≤ 2 ^ D.labW := q_sq_le_two_pow_labW D
  have hlab_lt : ∀ α : D.Lab, α.val < 2 ^ D.labW := fun α =>
    lt_of_lt_of_le (lt_trans (ZMod.val_lt α) hq_sq_lt) hpow
  intro ⟨γ₁, μ₁⟩ ⟨γ₂, μ₂⟩ heq
  have hv := packNat_inj (m := 4) (W := D.labW)
    (fun j => by fin_cases j <;> first | exact hlab_lt γ₁ | exact irrFields_lt D hq μ₁ 0 | exact irrFields_lt D hq μ₁ 1 | exact irrFields_lt D hq μ₁ 2)
    (fun j => by fin_cases j <;> first | exact hlab_lt γ₂ | exact irrFields_lt D hq μ₂ 0 | exact irrFields_lt D hq μ₂ 1 | exact irrFields_lt D hq μ₂ 2)
    heq
  have hγ : γ₁ = γ₂ := ZMod.val_injective _ (congrFun hv 0)
  have hμ : μ₁ = μ₂ := irrFields_inj D hq (funext fun i => by fin_cases i <;> first | exact congrFun hv 1 | exact congrFun hv 2 | exact congrFun hv 3)
  exact Prod.ext hγ hμ

lemma padTo_injective {m n : ℕ} (h : m ≤ n) : Function.Injective (padTo n (m := m)) := by
  intro a b hab
  funext i
  have hi := congrFun hab ⟨i.val, lt_of_lt_of_le i.isLt h⟩
  simpa [padTo, i.isLt] using hi

lemma padTo_padTo_exact {n m k : ℕ} (hnm : n ≤ m) (x : Qubits n) :
    padTo k (padTo m x) = padTo k x := by
  funext i
  dsimp only [padTo]
  by_cases hm : i.val < m <;> by_cases hn : i.val < n <;> simp [hm, hn]
  · omega

lemma input_fits (D : FieldData) (c : ℕ) : 4*D.labW+1 ≤ D.labW+suffixWidth D c := by
  have h := Nat.pow_le_pow_right (by omega : 0 < D.labW+2) (by omega : 2 ≤ c+2)
  unfold suffixWidth
  nlinarith [sq_nonneg (D.labW : ℤ)]

lemma gamma_inj (D : FieldData) : Function.Injective (gammaWord D) := by
  intro a b h
  apply ZMod.val_injective
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < D.labW
  · exact congrFun h ⟨k,hk⟩
  · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : D.labW ≤ k)
    have hh := q_sq_le_two_pow_labW D
    have ha := ZMod.val_lt a; have hb := ZMod.val_lt b
    change a.val < D.q-1 at ha; change b.val < D.q-1 at hb
    have hl : D.q-1 ≤ D.q^2 := (Nat.sub_le _ _).trans (Nat.le_self_pow (by decide) _)
    rw [Nat.testBit_lt_two_pow (by omega : a.val < 2^k),
        Nat.testBit_lt_two_pow (by omega : b.val < 2^k)]

def incl (D : FieldData) (c : ℕ) (x : Reg D) : Ambient D c := (x.1,physical D c x.1 x.2)

lemma encoding (D : FieldData) (c : ℕ) (x : Reg D) :
    ambientCode D c (incl D c x) = padTo (D.labW+suffixWidth D c) (gammaExtCode D x) := by
  obtain ⟨γ,o⟩ := x
  refine funext (Fin.addCases (fun i => ?_) fun j => ?_)
  · simp only [ambientCode,appendCode,incl,Fin.append_left]
    have h₁ : i.val < 4*D.labW+1 := by have := i.isLt; omega
    have h₂ : i.val < 4*D.labW := by have := i.isLt; omega
    cases o <;> simp only [padTo,Fin.val_castAdd,dif_pos h₁,gammaExtCode]
    all_goals
      change _ = Fin.append _ _ (Fin.castAdd 1 (⟨i.val,h₂⟩ : Fin (4*D.labW)))
      rw [Fin.append_left]
      simp [gammaWord,FieldData.gammaIrrCode,packNat,Nat.div_eq_of_lt i.isLt,Nat.mod_eq_of_lt i.isLt]
  · simp [ambientCode,appendCode,incl,physical]

lemma ext_inj (D : FieldData) (hq : 2 < D.q) : Function.Injective (gammaExtCode D) := by
  rintro ⟨γ,o⟩ ⟨δ,p⟩ h
  have bit (o : Out D) (γ : D.Lab) :
      gammaExtCode D (γ,o) (Fin.natAdd (4*D.labW) 0) = o.isRight := by
    cases o <;> simp [gammaExtCode]
  have hb := congrFun h (Fin.natAdd (4*D.labW) 0)
  rw [bit,bit] at hb
  cases o with
  | inl μ =>
    cases p with
    | inr ν => simp at hb
    | inl ν =>
      have hh : D.gammaIrrCode (γ,μ) = D.gammaIrrCode (δ,ν) := by
        funext i; simpa [gammaExtCode] using congrFun h (Fin.castAdd 1 i)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (gammaIrrCode_inj D hq hh)
      rfl
  | inr μ =>
    cases p with
    | inl ν => simp at hb
    | inr ν =>
      have hh : D.gammaIrrCode (γ,μ) = D.gammaIrrCode (δ,ν) := by
        funext i; simpa [gammaExtCode] using congrFun h (Fin.castAdd 1 i)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (gammaIrrCode_inj D hq hh)
      rfl

lemma incl_inj (D : FieldData) (hq : 2 < D.q) (c : ℕ) : Function.Injective (incl D c) := by
  intro x y h
  have he := congrArg (ambientCode D c) h
  rw [encoding,encoding] at he
  exact ext_inj D hq (padTo_injective (input_fits D c) he)

lemma phys_inj (D : FieldData) (hq : 2 < D.q) (c : ℕ) (γ : D.Lab) :
    Function.Injective (physical D c γ) := by
  intro o p h
  have hg := incl_inj D hq c (a₁ := (γ,o)) (a₂ := (γ,p)) (Prod.ext rfl h)
  exact congrArg Prod.snd hg

lemma zero_iso (n : ℕ) : (@zeroPhase n)ᴴ * zeroPhase = 1 := by
  classical
  rw [zeroPhase,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  ext i j; by_cases h : i=j
  · subst j; by_cases hz : i=(fun _ => false) <;> simp [hz]
  · simp [Matrix.diagonal_apply,Matrix.one_apply,h]

lemma conj_entry {n : ℕ} (F : Matrix (Qubits n) (Qubits n) ℂ) (hFF : F*Fᴴ=1)
    (i j : Qubits n) : ((F*(@zeroPhase n))*Fᴴ) i j =
      (1 : Matrix (Qubits n) (Qubits n) ℂ) i j -
      2*(F i (fun _ => false))*star (F j (fun _ => false)) := by
  classical
  let z : Qubits n := fun _ => false
  let E : Matrix (Qubits n) (Qubits n) ℂ := Matrix.diagonal fun k => if k=z then 1 else 0
  have he : @zeroPhase n = 1-(E+E) := by
    ext a b
    by_cases h : a=b
    · subst b; by_cases ha : a=(fun _ => false) <;> norm_num [zeroPhase,E,z,Matrix.diagonal_apply,Matrix.one_apply,ha]
    · simp [zeroPhase,E,Matrix.diagonal_apply,Matrix.one_apply,h]
  have houter : (F*E*Fᴴ) i j = F i z * star (F j z) := by
    rw [Matrix.mul_apply,Finset.sum_eq_single z]
    · simp [E,Matrix.mul_diagonal,Matrix.conjTranspose_apply]
    · intro k _ hk; simp [E,Matrix.mul_diagonal,hk]
    · simp
  rw [he,mul_sub,mul_add,mul_one,sub_mul,add_mul,hFF,Matrix.sub_apply,Matrix.add_apply,houter]
  ring

lemma prepared_occupied {D : FieldData} (hq : 2 < D.q) {c : ℕ} {b : Bool}
    {F : D.Lab → Matrix (Suffix D c) (Suffix D c) ℂ} (hF : PreparesNormal D c b F)
    {γ α : D.Lab} (ha : 2*α=γ) (hs : slot D α=b) (o : Out D) :
    F γ (physical D c γ o) (fun _ => false) = normal D γ α o := by
  rw [hF.1 γ α ha hs,Finset.sum_eq_single o]
  · simp
  · intro t _ ht; simp [(phys_inj D hq c γ).ne ht]
  · simp

lemma sub_entry {D : FieldData} (hq : 2 < D.q) {c : ℕ} {b : Bool}
    {F : D.Lab → Matrix (Suffix D c) (Suffix D c) ℂ} (hF : PreparesNormal D c b F)
    (hU : ∀ γ, F γ*(F γ)ᴴ=1) (γ : D.Lab) (o p : Out D) :
    (F γ * (@zeroPhase (suffixWidth D c)) * (F γ)ᴴ) (physical D c γ o) (physical D c γ p) = reflect D γ b o p := by
  rw [conj_entry _ (hU γ)]
  have hiff : physical D c γ o = physical D c γ p ↔ o=p := (phys_inj D hq c γ).eq_iff
  rcases root_cases D γ b with he | ⟨α,he,ha,hs⟩
  · simp [reflect,projector,he,hF.2 γ he,Matrix.one_apply,hiff]
  · simp [reflect,projector,he,outer,Matrix.vecMulVec_apply,
      prepared_occupied hq hF ha hs,Matrix.one_apply,hiff,mul_assoc]

lemma outside_entry {D : FieldData} {c : ℕ} {b : Bool}
    {F : D.Lab → Matrix (Suffix D c) (Suffix D c) ℂ} (hF : PreparesNormal D c b F)
    (hU : ∀ γ, F γ*(F γ)ᴴ=1) (γ : D.Lab) (o : Out D) (z : Suffix D c)
    (hz : ∀ t, physical D c γ t ≠ z) :
    (F γ * (@zeroPhase (suffixWidth D c)) * (F γ)ᴴ) z (physical D c γ o) = 0 := by
  rw [conj_entry _ (hU γ)]
  have hn := (hz o).symm
  rcases root_cases D γ b with he | ⟨α,he,ha,hs⟩
  · simp [Matrix.one_apply,hn,hF.2 γ he]
  · rw [hF.1 γ α ha hs z]
    simp [hz,Matrix.one_apply,hn]

lemma unpad {X : FieldData → Type} [∀ D, Fintype (X D)] {P : FieldData → Prop}
    {m n : FieldData → ℕ} {a : ∀ D, X D → Qubits (m D)} {b : ∀ D, X D → Qubits (n D)}
    {T : ∀ D, Matrix (X D) (X D) ℂ}
    (h : UniformlyImplementsOn P b b T) (hw : ∀ D, P D → m D ≤ n D)
    (hc : ∀ D, P D → ∀ x, b D x = padTo (n D) (a D x)) : UniformlyImplementsOn P a a T := by
  obtain ⟨w,C,f,c,hp,hf,hl,hi⟩ := h
  refine ⟨w,C,f,c,hp,hf,hl,?_⟩
  intro D hD k
  obtain ⟨h1,_,hg⟩ := hi D hD k
  refine ⟨(hw D hD).trans h1,(hw D hD).trans h1,?_⟩
  simpa only [hc D hD,padTo_padTo_exact (hw D hD)] using hg

set_option maxHeartbeats 1200000 in
theorem main (b : Bool) : UniformlyImplementsOn (fun D => 2 < D.q)
    (fun D => gammaExtCode D) (fun D => gammaExtCode D) (fun D => gate D b) := by
  obtain ⟨c,F,hprep,hU,hN⟩ := excNormal_preparation b
  have hfull (D : FieldData) (hD : 2 < D.q) :
      (subMat (F D))ᴴ * subMat (F D) = 1 ∧ subMat (F D) * (subMat (F D))ᴴ = 1 := by
    rw [block_star,block_mul,block_mul]
    constructor
    · simpa only [(hU D hD _).1] using (block_one (A := D.Lab) (X := Suffix D c))
    · simpa only [(hU D hD _).2] using (block_one (A := D.Lab) (X := Suffix D c))
  have hwidth : ∃ fw : Str → Str, PolyTimeComputable fw ∧
      ∀ D : FieldData, 2 < D.q → fw D.encData = encNat D.labW := by
    obtain ⟨fw,hp,hw⟩ := fieldWidths_poly.1
    exact ⟨fw,hp,fun D _ => hw D⟩
  have hmarker := uniformlyImplementsOn_frame gammaWord (zeroWordPhase_uniform c) (fun D _ => gamma_inj D) hwidth
  have hback := uniformlyImplementsOn_adjoint hprep (by
    intro D hd
    constructor
    · calc _ = _ := (hfull D hd).1
           _ = _ := by ext i j; simp [Matrix.one_apply]
    · calc _ = _ := (hfull D hd).2
           _ = _ := by ext i j; simp [Matrix.one_apply])
  have hmarkerIso (D : FieldData) : (frameMat (A := D.Lab) (@zeroPhase (suffixWidth D c)))ᴴ *
      frameMat (A := D.Lab) zeroPhase = 1 := by
    change (subMat (fun _ : D.Lab => @zeroPhase (suffixWidth D c)))ᴴ *
      subMat (fun _ : D.Lab => @zeroPhase (suffixWidth D c)) = 1
    rw [block_star,block_mul]
    simpa only [zero_iso] using (block_one (A := D.Lab) (X := Suffix D c))
  have hpost := uniformlyImplementsOn_seq hmarker hprep
    (fun D _ => norm_mulVec_le_of_iso _ (hmarkerIso D))
  have hcomp := uniformlyImplementsOn_seq hback hpost
    (fun D hD => norm_mulVec_le_of_iso _ (by simpa using (hfull D hD).2))
  let M := fun (D : FieldData) (γ : D.Lab) => F D γ * (@zeroPhase (suffixWidth D c)) * (F D γ)ᴴ
  have hM : UniformlyImplementsOn (fun D => 2 < D.q) (fun D => ambientCode D c)
      (fun D => ambientCode D c) (fun D => subMat (M D)) := by
    apply uniformlyImplementsOn_eq hcomp
    intro D _
    change (subMat (F D)*subMat (fun _ : D.Lab => @zeroPhase (suffixWidth D c)))*(subMat (F D))ᴴ = _
    rw [block_star,block_mul,block_mul]
  have hres := uniformlyImplementsOn_restrict (fun D => incl D c) (fun D => incl D c) hM
    (fun D hD => incl_inj D hD c) (fun D hD => incl_inj D hD c) (by
      rintro D hD ⟨γ,o⟩ ⟨δ,z⟩ hz
      by_cases hg : δ=γ
      · subst δ
        have hv (p : Out D) : physical D c γ p ≠ z := by
          intro he; exact hz (γ,p) (Prod.ext rfl he)
        simpa [incl,subMat,M] using outside_entry (hN D hD) (fun ξ => (hU D hD ξ).2) γ o z hv
      · simp [subMat,incl,hg])
  apply unpad (a := gammaExtCode) (hw := fun D _ => input_fits D c) (hc := fun D _ x => encoding D c x)
  apply uniformlyImplementsOn_eq hres
  intro D hD
  ext ⟨γ,o⟩ ⟨δ,p⟩
  by_cases hg : γ=δ
  · subst δ
    simpa [M,Matrix.submatrix,subMat,incl,gate] using
      sub_entry hD (hN D hD) (fun ξ => (hU D hD ξ).2) γ o p
  · simp [Matrix.submatrix,subMat,incl,gate,hg]

end ExceptionalConjugation

theorem solution (b : Bool) : UniformlyImplementsOn (fun D => 2 < D.q)
    (fun D => gammaExtCode D) (fun D => gammaExtCode D) (fun D => gate D b) := ExceptionalConjugation.main b
