-- Prove2me | solution 1 for GL2QFT.Circuits.branchInputPhase_uniform
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T07:27:40.999349+00:00
-- url     : https://prove2.me/submissions/42fabf2b-030c-4515-becf-a54420acb455
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_8a.hex_44.Thm_GL2QFT_Circuits_branchInputPhase_routing
import Theorems.hex_e1.hex_25.Thm_GL2QFT_Circuits_lemma_6_8_log_g
import Theorems.hex_fc.hex_8b.Thm_GL2QFT_Circuits_qftModN_phaseMul_uniform
import Theorems.hex_05.hex_4a.Thm_GL2QFT_Circuits_fieldWidths_poly
import Theorems.hex_2c.hex_fa.Thm_GL2QFT_Circuits_qMinusOne_encBin_poly
import Theorems.hex_40.hex_8f.Thm_GL2QFT_Circuits_uniformlyImplementsOn_adjoint
import Theorems.hex_0b.hex_5c.Thm_GL2QFT_Circuits_uniformlyImplementsOn_frame
import Theorems.hex_db.hex_0e.Thm_GL2QFT_Circuits_uniformlyImplementsOn_seq
import Theorems.hex_dd.hex_12.Thm_GL2QFT_Circuits_uniformlyImplementsOn_eq
import Theorems.hex_40.hex_42.Thm_GL2QFT_Circuits_uniformlyImplementsOn_restrict

noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.BranchInputOperands QAlgorithms QAlgorithms.Complexity
open GL2QFT.Supplement.TotalA GL2QFT.Supplement.AGammaGates
namespace RepeatedRoot

-- Finite-field exponent and injectivity lemmas adapted from dmitry’s Apache-2.0
-- Prove2Me submission b21c5de7-7614-4c40-845e-0dfba8fad98f.
lemma card_Fq (D : FieldData) : Fintype.card D.Fq = D.q := by
  have hdim : Module.finrank (ZMod D.p) D.Fq = D.r := by
    rw [(AdjoinRoot.powerBasis' D.f_monic).finrank, AdjoinRoot.powerBasis'_dim, D.f_deg]
  have hc := Module.card_eq_pow_finrank (K := ZMod D.p) (V := D.Fq)
  rw [ZMod.card, hdim] at hc
  exact hc

lemma card_Fq2 (D : FieldData) : Fintype.card D.Fq2 = D.q ^ 2 := by
  have hdim : Module.finrank D.Fq D.Fq2 = 2 := by
    rw [(AdjoinRoot.powerBasis' D.F_monic).finrank, AdjoinRoot.powerBasis'_dim, D.F_deg]
  have hc := Module.card_eq_pow_finrank (K := D.Fq) (V := D.Fq2)
  rw [card_Fq, hdim] at hc
  exact hc

lemma card_Fq_units (D : FieldData) : Fintype.card D.Fqˣ = D.q - 1 := by
  rw [Fintype.card_units, card_Fq]

lemma algebraMap_gen (D : FieldData) : algebraMap D.Fq D.Fq2 D.gen = D.h ^ (D.q + 1) := by
  unfold FieldData.gen
  have hnorm := @FiniteField.algebraMap_norm_eq_pow D.Fq D.Fq2 _ _ _ _ D.h
  rw [hnorm, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_Fq2, card_Fq]
  have hq : 1 < D.q := D.one_lt_q
  have hsq : D.q ^ 2 - 1 = (D.q + 1) * (D.q - 1) := by
    have hq2 : 1 ≤ D.q ^ 2 := Nat.one_le_pow 2 D.q (by omega)
    zify [Nat.le_of_lt hq, hq2]
    ring
  rw [hsq, Nat.mul_div_cancel _ (by omega)]

lemma orderOf_gen (D : FieldData) : orderOf D.gen = D.q - 1 := by
  let f : D.Fq →* D.Fq2 := (algebraMap D.Fq D.Fq2).toMonoidHom
  have hf : Function.Injective f := (algebraMap D.Fq D.Fq2).injective
  rw [← orderOf_injective f hf D.gen]
  change orderOf (algebraMap D.Fq D.Fq2 D.gen) = D.q - 1
  rw [algebraMap_gen, orderOf_pow' D.h (by omega), D.h_order]
  change (D.q ^ 2 - 1) / ((D.q ^ 2 - 1).gcd (D.q + 1)) = D.q - 1
  have hq : 1 < D.q := D.one_lt_q
  have hsq : D.q ^ 2 - 1 = (D.q - 1) * (D.q + 1) := by
    have hq2 : 1 ≤ D.q ^ 2 := Nat.one_le_pow 2 D.q (by omega)
    zify [Nat.le_of_lt hq, hq2]
    ring
  rw [hsq, Nat.gcd_eq_right (dvd_mul_left _ _), Nat.mul_div_cancel _ (by omega)]

lemma gen_ne_zero (D : FieldData) : D.gen ≠ 0 := by
  intro h
  have ho := orderOf_gen D
  rw [h, orderOf_zero] at ho
  have := D.one_lt_q
  omega

def uGen (D : FieldData) : D.Fqˣ := Units.mk0 D.gen (gen_ne_zero D)

lemma orderOf_uGen (D : FieldData) : orderOf (uGen D) = D.q - 1 := by
  rw [← orderOf_injective (Units.coeHom D.Fq) Units.val_injective (uGen D)]
  exact orderOf_gen D

lemma exists_pow_gen (D : FieldData) {x : D.Fq} (hx : x ≠ 0) : ∃ n : ℕ, D.gen ^ n = x := by
  let u := uGen D
  let φ : Fin (D.q - 1) → D.Fqˣ := fun k => u ^ k.val
  have hinj : Function.Injective φ := by
    intro i j hij
    have heq : u ^ i.val = u ^ j.val := hij
    rw [pow_eq_pow_iff_modEq, orderOf_uGen] at heq
    change i.val % (D.q - 1) = j.val % (D.q - 1) at heq
    ext
    rwa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at heq
  have hcard : Fintype.card (Fin (D.q - 1)) = Fintype.card D.Fqˣ := by
    rw [Fintype.card_fin, card_Fq_units]
  have hbij := (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩
  obtain ⟨k, hk⟩ := hbij.2 (Units.mk0 x hx)
  exact ⟨k.val, by simpa [φ, u, uGen] using congrArg Units.val hk⟩

lemma gen_pow_dlog (D : FieldData) {x : D.Fq} (hx : x ≠ 0) : D.gen ^ D.dlog x = x := by
  unfold FieldData.dlog
  rw [dif_pos (exists_pow_gen D hx)]
  exact Nat.find_spec (exists_pow_gen D hx)

lemma gen_pow_dlogLab (D : FieldData) {x : D.Fq} (hx : x ≠ 0) :
    D.gen ^ (D.dlogLab x).val = x := by
  have : NeZero (D.q - 1) := ⟨by have := D.one_lt_q; omega⟩
  have hval : (D.dlogLab x).val = D.dlog x % (D.q - 1) := by
    change ZMod.val (Nat.cast (D.dlog x) : ZMod (D.q - 1)) = _
    rw [ZMod.val_natCast]
  rw [hval, ← orderOf_gen D, pow_mod_orderOf]
  exact gen_pow_dlog D hx

lemma eq_dlogLab_of_pow (D : FieldData) {x : D.Fq} (hx : x ≠ 0) {d : D.Lab}
    (hd : D.gen ^ d.val = x) : d = D.dlogLab x := by
  have : NeZero (D.q - 1) := ⟨by have := D.one_lt_q; omega⟩
  have heq : D.gen ^ d.val = D.gen ^ (D.dlogLab x).val := hd.trans (gen_pow_dlogLab D hx).symm
  have hmod : d.val ≡ (D.dlogLab x).val [MOD orderOf D.gen] := by
    have h1 : (uGen D) ^ d.val = (uGen D) ^ (D.dlogLab x).val := by
      apply Units.ext
      simpa [Units.val_pow_eq_pow_val, uGen] using heq
    rw [pow_eq_pow_iff_modEq, orderOf_uGen] at h1
    rwa [orderOf_gen]
  rw [orderOf_gen] at hmod
  exact ZMod.val_injective _ (Nat.ModEq.eq_of_lt_of_lt hmod (ZMod.val_lt d) (ZMod.val_lt _))


lemma tagCode_inl_bit (D : FieldData) (x : D.Fq) (k : ℕ) (hk : k < (D.r + 1) * D.labW) :
    D.tagCode (.inl x) ⟨k, hk⟩ =
      (if k < D.labW then false else (D.digit x (k / D.labW - 1)).testBit (k % D.labW)) := by
  have hq : 2 ≤ D.q := D.one_lt_q
  have hL : 0 < D.labW := by
    have : 4 ≤ D.q ^ 2 := by rw [sq]; exact Nat.mul_le_mul hq hq
    exact Nat.clog_pos (by decide) (by omega)
  dsimp only [FieldData.tagCode, packNat]
  by_cases h1 : k < D.labW
  · have hdiv0 : k / D.labW = 0 := Nat.div_eq_of_lt h1
    simp [h1, hdiv0]
  · have hdiv_pos : 1 ≤ k / D.labW := Nat.div_pos (not_lt.mp h1) hL
    have hdiv_ne : k / D.labW ≠ 0 := by omega
    simp [h1, hdiv_pos, hdiv_ne]

def polyEvalFq (D : FieldData) (v : ℕ → ℕ) : D.Fq :=
  ∑ j ∈ Finset.range D.r, ((v j : ℕ) : D.Fq) * (AdjoinRoot.root D.f) ^ j

lemma polyEvalFq_congr (D : FieldData) {u v : ℕ → ℕ} (h : ∀ j < D.r, u j = v j) :
    polyEvalFq D u = polyEvalFq D v := by
  unfold polyEvalFq
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (Finset.mem_range.mp hj)]

lemma polyEvalFq_digits (D : FieldData) (x : D.Fq) :
    polyEvalFq D (fun j => D.digit x j) = x := by
  let P := AdjoinRoot.modByMonicHom D.f_monic x
  have hmk : AdjoinRoot.mk D.f P = x := by
    induction x using AdjoinRoot.induction_on with
    | ih q =>
      have hdiv := congrArg (AdjoinRoot.mk D.f) (Polynomial.modByMonic_add_div q D.f)
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at hdiv
      simpa [P, AdjoinRoot.modByMonicHom_mk D.f_monic q] using hdiv
  have hP_deg : P = ∑ j ∈ Finset.range D.r, Polynomial.C (P.coeff j) * Polynomial.X ^ j := by
    by_cases h0 : P = 0
    · simp [h0]
    · have hdeg_lt : P.degree < D.f.degree := by
        induction x using AdjoinRoot.induction_on with
        | ih q =>
          dsimp only [P]
          rw [AdjoinRoot.modByMonicHom_mk D.f_monic q]
          exact Polynomial.degree_modByMonic_lt q D.f_monic
      have hlt : P.natDegree < D.r := by
        rw [← D.f_deg]
        exact Polynomial.natDegree_lt_natDegree h0 hdeg_lt
      simpa [Polynomial.C_mul_X_pow_eq_monomial] using Polynomial.as_sum_range' P D.r hlt
  have hev := congrArg (AdjoinRoot.mk D.f) hP_deg
  rw [hmk, map_sum] at hev
  have hdigit : ∀ j, ((D.digit x j : ℕ) : D.Fq) = AdjoinRoot.of D.f (P.coeff j) := fun j => by
    dsimp only [FieldData.digit, P]
    rw [← map_natCast (AdjoinRoot.of D.f), ZMod.natCast_zmod_val]
  unfold polyEvalFq
  conv_rhs => rw [hev]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, hdigit]

lemma digitW_pos (D : FieldData) : 1 ≤ D.digitW :=
  Nat.clog_pos (by decide) D.hp.two_le

lemma digitW_le_labW (D : FieldData) : D.digitW ≤ D.labW := by
  unfold FieldData.digitW FieldData.labW
  have hpq : D.p ≤ D.q ^ 2 := by
    have hq2 : D.q ≤ D.q ^ 2 := Nat.le_self_pow (by decide) D.q
    have hp_q : D.p ≤ D.q := by
      change D.p ≤ D.p ^ D.r
      exact Nat.le_self_pow D.hr.ne' D.p
    exact le_trans hp_q hq2
  exact Nat.clog_mono_right 2 hpq

lemma digit_lt_p (D : FieldData) (x : D.Fq) (j : ℕ) : D.digit x j < D.p :=
  ZMod.val_lt _

lemma digit_testBit_of_ge (D : FieldData) (x : D.Fq) (j i : ℕ) (hi : D.digitW ≤ i) :
    (D.digit x j).testBit i = false := by
  have hlt : D.digit x j < 2 ^ D.digitW :=
    lt_of_lt_of_le (digit_lt_p D x j) (Nat.le_pow_clog (by decide : 1 < 2) D.p)
  have hlt_i : D.digit x j < 2 ^ i :=
    lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hi)
  exact Nat.testBit_eq_false_of_lt hlt_i

lemma tagCode_inl_injective (D : FieldData) : Function.Injective (fun a : D.Fq => D.tagCode (.inl a)) := by
  intro a₁ a₂ h
  have hd : ∀ j < D.r, D.digit a₁ j = D.digit a₂ j := fun j hj => by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < D.digitW
    · have hk : (j + 1) * D.labW + i < (D.r + 1) * D.labW := by
        have h1 : i < D.labW := lt_of_lt_of_le hi (digitW_le_labW D)
        calc (j + 1) * D.labW + i < (j + 1) * D.labW + D.labW := by omega
          _ = (j + 2) * D.labW := by ring
          _ ≤ (D.r + 1) * D.labW := Nat.mul_le_mul_right _ (by omega)
      have hbit := congrArg (fun f : Qubits ((D.r + 1) * D.labW) => f ⟨(j + 1) * D.labW + i, hk⟩) h
      dsimp only at hbit
      rw [tagCode_inl_bit D a₁ _ hk, tagCode_inl_bit D a₂ _ hk] at hbit
      have hlab0 : 0 < D.labW := Nat.le_trans (digitW_pos D) (digitW_le_labW D)
      have hge : ¬ ((j + 1) * D.labW + i < D.labW) := by
        have : D.labW ≤ (j + 1) * D.labW := Nat.le_mul_of_pos_left _ (by omega); omega
      have hdiv : ((j + 1) * D.labW + i) / D.labW - 1 = j := by
        rw [add_comm ((j + 1) * D.labW) i, Nat.add_mul_div_right _ _ hlab0, Nat.div_eq_of_lt (lt_of_lt_of_le hi (digitW_le_labW D))]; omega
      have hmod : ((j + 1) * D.labW + i) % D.labW = i := by
        rw [add_comm ((j + 1) * D.labW) i, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (lt_of_lt_of_le hi (digitW_le_labW D))]
      simpa [hge, hdiv, hmod] using hbit
    · rw [digit_testBit_of_ge D a₁ j i (not_lt.mp hi), digit_testBit_of_ge D a₂ j i (not_lt.mp hi)]
  rw [← polyEvalFq_digits D a₁, ← polyEvalFq_digits D a₂]
  exact polyEvalFq_congr D hd

private theorem norm_action_of_iso {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (M : Matrix Y X ℂ) (h : M.conjTranspose * M = 1) (ψ : EuclideanSpace ℂ X) :
    ‖WithLp.toLp 2 (M.mulVec ψ.ofLp)‖ ≤ ‖ψ‖ := by
  let T := M.toEuclideanLin
  have ht : T.adjoint (T ψ) = ψ := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change WithLp.toLp 2 (M.conjTranspose.mulVec (M.mulVec ψ.ofLp)) = ψ
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec, WithLp.toLp_ofLp]
  have hi := LinearMap.adjoint_inner_left T ψ (T ψ)
  rw [ht, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
  have hn : ‖ψ‖ ^ 2 = ‖T ψ‖ ^ 2 := by exact_mod_cast hi
  change ‖T ψ‖ ≤ ‖ψ‖
  nlinarith [norm_nonneg ψ, norm_nonneg (T ψ)]


private lemma dlog_lt (D : FieldData) {x : D.Fq} (hx : x ≠ 0) : D.dlog x < D.q - 1 := by
  have hq : 1 < D.q := D.one_lt_q
  have h := exists_pow_gen D hx
  by_contra hge
  push Not at hge
  have hlt : D.dlog x % (D.q - 1) < D.q - 1 := Nat.mod_lt _ (by omega)
  have hpow : D.gen ^ (D.dlog x % (D.q - 1)) = x := by
    have hmod := Nat.div_add_mod (D.dlog x) (D.q - 1)
    have hgen : D.gen ^ (D.q - 1) = 1 := by
      rw [← orderOf_gen D]; exact pow_orderOf_eq_one D.gen
    calc D.gen ^ (D.dlog x % (D.q - 1))
        = (D.gen ^ (D.q - 1)) ^ (D.dlog x / (D.q - 1)) * D.gen ^ (D.dlog x % (D.q - 1)) := by
            rw [hgen, one_pow, one_mul]
      _ = D.gen ^ ((D.q - 1) * (D.dlog x / (D.q - 1)) + D.dlog x % (D.q - 1)) := by
            rw [pow_add, pow_mul]
      _ = D.gen ^ D.dlog x := by rw [hmod]
      _ = x := gen_pow_dlog D hx
  have hmin : Nat.find h ≤ D.dlog x % (D.q - 1) := Nat.find_min' h hpow
  have hd : D.dlog x = Nat.find h := by simp [FieldData.dlog, dif_pos h]
  omega

private theorem widthBound : ∃ c : ℕ, ∀ D : FieldData, 2 < D.q →
    D.labW ≤ c * (Nat.log 2 D.q + 2)^c := by
  refine ⟨2,fun D _ => ?_⟩
  have h : D.labW ≤ 2 * (Nat.log 2 D.q + 1) := by
    unfold FieldData.labW
    rw [Nat.clog_le_iff_le_pow (by decide)]
    have hq := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) D.q).le
    calc D.q ^ 2 ≤ (2 ^ (Nat.log 2 D.q + 1)) ^ 2 := Nat.pow_le_pow_left hq 2
      _ = 2 ^ (2 * (Nat.log 2 D.q + 1)) := by rw [← pow_mul]; ring_nf
  nlinarith

private theorem restrict_computation {P : FieldData → Prop} {u : FieldData → ℕ}
    (h : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, f D.encData = encNat (u D)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (u D) := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,hf,fun D _ => he D⟩


private abbrev P := fun D : FieldData => 2 < D.q
private def mat (D : FieldData) : Matrix (D.Lab × D.Lab) (D.Lab × D.Lab) ℂ :=
  Matrix.of fun y x => if y=x then
    Complex.exp (2*Real.pi*Complex.I*((x.1.val*x.2.val : ℕ) : ℂ)/((D.q-1 : ℕ) : ℂ)) else 0

private theorem code_inj (D : FieldData) :
    Function.Injective (zmodCode D.labW (D.q-1)) := by
  intro x y h
  apply ZMod.val_injective
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < D.labW
  · exact congrFun h ⟨k,hk⟩
  · have hp : D.q^2 ≤ 2^D.labW := Nat.le_pow_clog (by decide) _
    have hq := D.one_lt_q
    have hl : D.q ≤ D.q^2 := by nlinarith
    have hm : D.q-1 ≤ 2^D.labW := (Nat.sub_le _ _).trans (hl.trans hp)
    have hb : 2^D.labW ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((ZMod.val_lt x).trans_le (hm.trans hb)),
      Nat.testBit_lt_two_pow ((ZMod.val_lt y).trans_le (hm.trans hb))]


private lemma phase : UniformlyImplementsOn P
    (fun D => appendCode (zmodCode D.labW (D.q-1)) (zmodCode D.labW (D.q-1)))
    (fun D => appendCode (zmodCode D.labW (D.q-1)) (zmodCode D.labW (D.q-1))) mat := by
  apply qftModN_phaseMul_uniform (P := P) (fun D => D.q-1) FieldData.labW
  · intro D hq
    have h := Nat.le_pow_clog (by decide : 1 < 2) (D.q^2)
    have h1 := D.one_lt_q
    change 1 ≤ D.q-1 ∧ D.q-1 ≤ 2^(Nat.clog 2 (D.q^2))
    have : D.q ≤ D.q^2 := by nlinarith
    omega
  · obtain ⟨f,hf,he⟩ := qMinusOne_encBin_poly
    exact ⟨f,hf,fun D _ => he D⟩
  · exact restrict_computation fieldWidths_poly.1
  · exact widthBound

private lemma view_inj (D : FieldData) : Function.Injective (view D) := by
  intro x y h
  exact Prod.ext (congrArg (fun z : D.Fq × (D.Lab × D.Lab) => z.2.1) h)
    (congrArg Prod.fst h)

private def logField (D : FieldData) (x : D.Fq) : Option D.Lab :=
  if x=0 then none else some (D.dlogLab x)

private theorem phi_eq (D : FieldData) : permMat (logField D) = phiLog D := by
  ext c a
  cases c with
  | none => by_cases ha : a=0 <;> simp [permMat,logField,phiLog,ha]
  | some d =>
    by_cases ha : a=0
    · simp [permMat,logField,phiLog,ha]
    · have hi : d=D.dlogLab a ↔ D.gen^d.val=a := by
        constructor
        · rintro rfl
          exact gen_pow_dlogLab D ha
        · exact eq_dlogLab_of_pow D ha
      simp [permMat,phiLog,logField,ha,hi]


private lemma s_nonzero (D : FieldData) (t : D.Fq) : scalar D t ≠ 0 := by
  unfold scalar
  split
  next h => exact inv_ne_zero (Ring.two_ne_zero h.2.1)
  next => exact one_ne_zero

private lemma log_on_P : UniformlyImplementsOn P
    (fun D (x : D.Fq) => D.tagCode (.inl x))
    (fun D (e : Option D.Lab) => D.tagCode (D.xEmb e))
    (fun D => permMat (logField D)) := by
  obtain ⟨ws,cs,f,c,hf,hp,hl,ha⟩ := lemma_6_8_log_g
  refine ⟨ws,cs,f,c,hf,fun D _ => hp D trivial,fun D _ => hl D trivial,?_⟩
  intro D _ k
  dsimp only
  rw [phi_eq]
  exact ha D trivial k

private def inView (D : FieldData) (p : D.Lab × D.Fq) : D.Fq × (D.Lab × D.Fq) :=
  (p.2,p.1,scalar D p.2)
private def outView (D : FieldData) (p : D.Lab × D.Fq) : D.Fq × (D.Lab × Option D.Lab) :=
  (p.2,p.1,some (D.dlogLab (scalar D p.2)))

private lemma frames_perm {A B X Y : Type} [DecidableEq A] [DecidableEq B] [DecidableEq Y]
    (f : X → Y) :
    (frameMat (A := A) (frameMat (A := B) (permMat f))) =
      permMat (fun z : A × (B × X) => (z.1,z.2.1,f z.2.2)) := by
  ext ⟨a,b,y⟩ ⟨a',b',x⟩
  by_cases ha : a=a' <;> by_cases hb : b=b' <;> simp [frameMat,permMat,ha,hb]

private lemma logged : UniformlyImplementsOn P beforeLog
    (fun D p => tagged D (view D p)) (fun _ => 1) := by
  let ch := fun (D : FieldData) => zmodCode D.labW (D.q-1)
  let sc := fun (D : FieldData) (a : D.Fq) => D.tagCode (.inl a)
  have h₁ := uniformlyImplementsOn_frame ch log_on_P (fun D _ => code_inj D)
    (restrict_computation fieldWidths_poly.1)
  have h₂ := uniformlyImplementsOn_frame sc h₁ (fun D _ => tagCode_inl_injective D)
    (restrict_computation fieldWidths_poly.2.1)
  have hp := uniformlyImplementsOn_eq h₂ (fun D _ => frames_perm (logField D))
  have hi (D : FieldData) : Function.Injective (inView D) := fun _ _ h =>
    Prod.ext (congrArg (fun z : D.Fq × (D.Lab × D.Fq) => z.2.1) h) (congrArg Prod.fst h)
  have ho (D : FieldData) : Function.Injective (outView D) := fun _ _ h =>
    Prod.ext (congrArg (fun z : D.Fq × (D.Lab × Option D.Lab) => z.2.1) h) (congrArg Prod.fst h)
  have matchView (D : FieldData) (p : D.Lab × D.Fq) :
      ((inView D p).1,(inView D p).2.1,logField D (inView D p).2.2) = outView D p := by
    simp [inView,outView,logField,s_nonzero]
  apply uniformlyImplementsOn_eq (uniformlyImplementsOn_restrict inView outView hp
    (fun D _ => hi D) (fun D _ => ho D) (by
      intro D _ x y hy
      simp [permMat,matchView,Ne.symm (hy x)]))
  intro D _
  ext y x
  simp [permMat,matchView,Matrix.one_apply,(ho D).eq_iff]

private lemma operands : UniformlyImplementsOn P gammaFqCode code (fun _ => 1) := by
  have hr := uniformlyImplementsOn_restrict view view branchInputPhase_routing.2
    (fun D _ => view_inj D) (fun D _ => view_inj D) (by
      intro D _ x y hy
      rw [Matrix.one_apply_ne (Ne.symm (hy x))])
  have hl := uniformlyImplementsOn_eq (Φ' := fun D => (1 : Matrix (D.Lab × D.Fq) (D.Lab × D.Fq) ℂ)) hr (by
    intro D _
    ext y x
    simp [Matrix.one_apply,(view_inj D).eq_iff])
  have front := uniformlyImplementsOn_seq branchInputPhase_routing.1 logged (by intro D _ ψ; simp)
  have h := uniformlyImplementsOn_eq front (fun D _ => Matrix.mul_one _)
  apply uniformlyImplementsOn_eq (uniformlyImplementsOn_seq h hl (by intro D _ ψ; simp))
  intro D _
  simp

private lemma phase_entry (D : FieldData) (x : D.Lab × D.Fq) :
    mat D (view D x).2 (view D x).2 = branchInputPhase D x := by
  classical
  simp only [mat,Matrix.of_apply,if_true,view,scalar,branchInputPhase]
  split_ifs with h
  · have hz : (2 : D.Fq)⁻¹ ≠ 0 := inv_ne_zero (Ring.two_ne_zero h.2.1)
    simp [FieldData.chi,hz,FieldData.dlogLab,ZMod.val_natCast,Nat.mod_eq_of_lt (dlog_lt D hz)]
  · have hlog : D.dlog 1 = 0 := by
      have he : ∃ n : ℕ, D.gen^n = 1 := ⟨0,pow_zero _⟩
      simp only [FieldData.dlog,dif_pos he]
      exact Nat.eq_zero_of_le_zero (Nat.find_min' he (pow_zero _))
    simp [FieldData.dlogLab,hlog]

private lemma framed : UniformlyImplementsOn P code code
    (fun D => Matrix.diagonal (branchInputPhase D)) := by
  let ff := fun (D : FieldData) (a : D.Fq) => D.tagCode (.inl a)
  have hf := uniformlyImplementsOn_frame ff phase (fun D _ => tagCode_inl_injective D)
    (restrict_computation fieldWidths_poly.2.1)
  have hr := uniformlyImplementsOn_restrict view view hf (fun D _ => view_inj D)
    (fun D _ => view_inj D) (by
      intro D _ x y h
      have ne := h x
      by_cases he : y.1 = (view D x).1
      · have h2 : y.2 ≠ (view D x).2 := fun e => ne (Prod.ext he e).symm
        simp [frameMat,mat,he,h2]
      · simp [frameMat,he])
  apply uniformlyImplementsOn_eq hr
  intro D _
  ext y x
  by_cases he : y=x
  · subst y
    simpa [frameMat] using phase_entry D x
  · have hxy : view D y ≠ view D x := fun e => he (view_inj D e)
    by_cases h1 : (view D y).1 = (view D x).1
    · have h2 : (view D y).2 ≠ (view D x).2 := fun e => hxy (Prod.ext h1 e)
      simp [frameMat,mat,Matrix.diagonal_apply_ne _ he,h1,h2]
    · simp [frameMat,Matrix.diagonal_apply_ne _ he,h1]

private lemma diag_iso (D : FieldData) :
    (Matrix.diagonal (branchInputPhase D)).conjTranspose * Matrix.diagonal (branchInputPhase D) = 1 := by
  rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
  congr 1
  funext x
  change star (branchInputPhase D x) * branchInputPhase D x = 1
  rw [Complex.star_def, Complex.conj_mul']
  simp [Complex.normSq_eq_norm_sq,branchInputPhase_norm]

end RepeatedRoot
open RepeatedRoot
theorem solution : UniformlyImplementsOn (fun D => 2 < D.q)
    (fun D => gammaFqCode D) (fun D => gammaFqCode D)
    (fun D => Matrix.diagonal (branchInputPhase D)) := by
  have back := uniformlyImplementsOn_adjoint operands (by intro D _; constructor <;> simp <;> ext i j <;> simp [Matrix.one_apply])
  have front := uniformlyImplementsOn_seq operands framed (by intro D _ ψ; simp)
  have ha := uniformlyImplementsOn_eq front (fun D _ => Matrix.mul_one _)
  apply uniformlyImplementsOn_eq (uniformlyImplementsOn_seq ha back
    (fun D _ => norm_action_of_iso _ (diag_iso D)))
  intro D _
  simp
end
