-- Prove2me | solution 1 for RandomDimReduction.Channel.exists_unitaryCircuit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:13:31.472814+00:00
-- url     : https://prove2.me/submissions/c51adc36-3d4a-4e33-be72-d7a07484f118

-- Self-contained proof of RandomDimReduction.Channel.RTP_efficient.
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_25.hex_26.Def_RandomDimReduction_Channel_Circuits
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond
import Definitions.hex_3a.hex_04.Def_RandomDimReduction_Channel_Representations
import Definitions.hex_52.hex_05.Def_RandomDimReduction_Channel_Schur
import Definitions.hex_f5.hex_95.Def_WildeQIT_EntBreaking_IsQuantumChannel
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
set_option linter.defProp false


-- BEGIN Solutions.RepresentationReindex
section p2mFlat_Solutions_RepresentationReindex

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma reindex_mul {a b c a' b' c' : Type} [Fintype b] [Fintype b']
    (ea : a ≃ a') (eb : b ≃ b') (ec : c ≃ c') (A : Matrix a b ℂ) (B : Matrix b c ℂ) :
    (Matrix.reindex ea eb A * Matrix.reindex eb ec B : Matrix a' c' ℂ) = Matrix.reindex ea ec (A * B) :=
  Matrix.reindexLinearEquiv_mul ℂ ℂ ea eb ec A B

lemma reindex_one {a b : Type} [DecidableEq a] [DecidableEq b] (e : a ≃ b) :
    Matrix.reindex e e (1 : Op a) = 1 := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply]

def reindexStarAlgEquiv {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (e : a ≃ b) : Op a ≃⋆ₐ[ℂ] Op b :=
  { Matrix.reindexAlgEquiv ℂ ℂ e with
    map_star' := by intro M; rfl
    map_smul' := by intro c M; rfl }

def reindexUnitaryHom {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (e : a ≃ b) : Matrix.unitaryGroup a ℂ →* Matrix.unitaryGroup b ℂ where
  toFun U := ⟨Matrix.reindex e e (U : Op a), Unitary.map_mem (reindexStarAlgEquiv e) U.property⟩
  map_one' := by apply Subtype.ext; exact reindex_one e
  map_mul' U V := by apply Subtype.ext; exact (reindex_mul e e e _ _).symm

lemma reindexUnitaryHom_coe {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (e : a ≃ b) (U : Matrix.unitaryGroup a ℂ) :
    (reindexUnitaryHom e U : Op b) = Matrix.reindex e e (U : Op a) := rfl

def finiteRepDecomposition {G L a : Type} [Group G] [Fintype L] [DecidableEq L]
    [Fintype a] [DecidableEq a] (m dim : L → ℕ)
    (r : G →* Matrix.unitaryGroup a ℂ)
    (rho : ∀ l, G →* Matrix.unitaryGroup (Fin (dim l)) ℂ)
    (T : Matrix (RepIndex m dim) a ℂ) (hL : T * Tᴴ = 1) (hR : Tᴴ * T = 1)
    (hI : ∀ g, T * (r g : Op a) * Tᴴ = Matrix.blockDiagonal'
      (fun l => Matrix.kronecker (1 : Op (Fin (m l))) (rho l g : Op (Fin (dim l))))) :
    RepDecomposition m dim ((reindexUnitaryHom (Fintype.equivFin a)).comp r) rho where
  T := Matrix.reindex (Equiv.refl _) (Fintype.equivFin a) T
  left_unitary := by
    rw [show Classical.decEq L = (inferInstance : DecidableEq L) from Subsingleton.elim _ _]
    rw [Matrix.conjTranspose_reindex, reindex_mul, hL]
    exact reindex_one _
  right_unitary := by
    rw [Matrix.conjTranspose_reindex, reindex_mul, hR]
    exact reindex_one _
  intertwines g := by
    rw [show Classical.decEq L = (inferInstance : DecidableEq L) from Subsingleton.elim _ _]
    change Matrix.reindex (Equiv.refl _) (Fintype.equivFin a) T *
      Matrix.reindex (Fintype.equivFin a) (Fintype.equivFin a) (r g : Op a) *
      (Matrix.reindex (Equiv.refl _) (Fintype.equivFin a) T)ᴴ = _
    rw [Matrix.conjTranspose_reindex, reindex_mul, reindex_mul, hI g]
    rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_RepresentationReindex
-- END Solutions.RepresentationReindex

-- BEGIN Solutions.GateUnitaries
section p2mFlat_Solutions_GateUnitaries

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma gateMatrix_one_reindex {w : ℕ} (i : Fin w) (U : Matrix.unitaryGroup Bool ℂ) :
    gateMatrix (.one i U) = Matrix.reindex (Equiv.funSplitAt i Bool).symm (Equiv.funSplitAt i Bool).symm
      (Matrix.kronecker (U : Op Bool) (1 : Op ({t : Fin w // t ≠ i} → Bool))) := by
  ext x y
  simp only [gateMatrix,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm,Equiv.funSplitAt_apply,
    Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.one_apply]
  have he : (fun t : {t : Fin w // t ≠ i} => x t.val) = (fun t : {t : Fin w // t ≠ i} => y t.val) ↔
      ∀ t : Fin w, t ≠ i → x t = y t := by
    simp [funext_iff,Subtype.forall]
  simp only [he]
  split_ifs <;> simp

lemma gateMatrix_one_unitary {w : ℕ} (i : Fin w) (U : Matrix.unitaryGroup Bool ℂ) :
    gateMatrix (.one i U) ∈ Matrix.unitaryGroup (Bits w) ℂ := by
  rw [gateMatrix_one_reindex]
  have h := Matrix.kronecker_mem_unitary U.property
    (show (1 : Op ({t : Fin w // t ≠ i} → Bool)) ∈ unitary _ from one_mem _)
  exact Unitary.map_mem (reindexStarAlgEquiv (Equiv.funSplitAt i Bool).symm) h

def splitBitsTwo {w : ℕ} (i j : Fin w) (hij : i ≠ j) :
    Bits w ≃ (Bool × Bool) × ({t : {t : Fin w // t ≠ i} // t ≠ ⟨j,Ne.symm hij⟩} → Bool) :=
  ((Equiv.funSplitAt i Bool).trans (Equiv.prodCongr (Equiv.refl Bool)
    (Equiv.funSplitAt (⟨j,Ne.symm hij⟩ : {t : Fin w // t ≠ i}) Bool))).trans
      (Equiv.prodAssoc Bool Bool _).symm

lemma splitBitsTwo_apply {w : ℕ} (i j : Fin w) (hij : i ≠ j) (x : Bits w) :
    splitBitsTwo i j hij x = ((x i,x j),fun t => x t.val.val) := rfl

lemma gateMatrix_two_reindex {w : ℕ} (i j : Fin w) (hij : i ≠ j)
    (U : Matrix.unitaryGroup (Bool × Bool) ℂ) :
    gateMatrix (.two i j hij U) = Matrix.reindex (splitBitsTwo i j hij).symm (splitBitsTwo i j hij).symm
      (Matrix.kronecker (U : Op (Bool × Bool))
        (1 : Op ({t : {t : Fin w // t ≠ i} // t ≠ ⟨j,Ne.symm hij⟩} → Bool))) := by
  ext x y
  simp only [gateMatrix,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm,splitBitsTwo_apply,
    Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.one_apply]
  have he : (fun t : {t : {t : Fin w // t ≠ i} // t ≠ ⟨j,Ne.symm hij⟩} => x t.val.val) =
      (fun t : {t : {t : Fin w // t ≠ i} // t ≠ ⟨j,Ne.symm hij⟩} => y t.val.val) ↔
      ∀ t : Fin w, t ≠ i → t ≠ j → x t = y t := by
    constructor
    · intro h t hti htj
      exact congrFun h ⟨⟨t,hti⟩,fun h => htj (congrArg Subtype.val h)⟩
    · intro h
      funext t
      exact h t.val.val t.val.property (fun he => t.property (Subtype.ext he))
  simp only [he]
  split_ifs <;> simp

lemma gateMatrix_two_unitary {w : ℕ} (i j : Fin w) (hij : i ≠ j)
    (U : Matrix.unitaryGroup (Bool × Bool) ℂ) :
    gateMatrix (.two i j hij U) ∈ Matrix.unitaryGroup (Bits w) ℂ := by
  rw [gateMatrix_two_reindex]
  have h := Matrix.kronecker_mem_unitary U.property
    (show (1 : Op ({t : {t : Fin w // t ≠ i} // t ≠ ⟨j,Ne.symm hij⟩} → Bool)) ∈ unitary _ from one_mem _)
  exact Unitary.map_mem (reindexStarAlgEquiv (splitBitsTwo i j hij).symm) h

lemma gateMatrix_unitary {w : ℕ} (g : Gate w) : gateMatrix g ∈ Matrix.unitaryGroup (Bits w) ℂ := by
  cases g with
  | one i U => exact gateMatrix_one_unitary i U
  | two i j hij U => exact gateMatrix_two_unitary i j hij U

lemma circuitUnitary_unitary {a b : ℕ} (C : Circuit a b) :
    circuitUnitary C ∈ Matrix.unitaryGroup (Bits C.wires) ℂ := by
  unfold circuitUnitary
  generalize C.gates = gs
  suffices ∀ V : Op (Bits C.wires), V ∈ Matrix.unitaryGroup (Bits C.wires) ℂ →
      gs.foldl (fun U g => gateMatrix g * U) V ∈ Matrix.unitaryGroup (Bits C.wires) ℂ from this 1 (one_mem _)
  induction gs with
  | nil => intro V hV; exact hV
  | cons g gs ih => intro V hV; exact ih _ (mul_mem (gateMatrix_unitary g) hV)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_GateUnitaries
-- END Solutions.GateUnitaries

-- BEGIN Solutions.Encoding
section p2mFlat_Solutions_Encoding

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma qubits_zero_dim_le_one {d : ℕ} (h : qubits d = 0) : d ≤ 1 := by
  have hd := Nat.le_pow_clog (by decide : 1 < 2) d
  change d ≤ 2 ^ qubits d at hd
  simpa only [h,pow_zero] using hd

lemma encodedWord_injective (n d : ℕ) : Function.Injective (@encodedWord n d) := by
  intro x y hxy
  by_cases hq : qubits d = 0
  · have hd := qubits_zero_dim_le_one hq
    funext i
    exact Fin.ext (by have hx := (x i).isLt;have hy := (y i).isLt;omega)
  · have hqpos : 0 < qubits d := Nat.pos_of_ne_zero hq
    funext i
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < qubits d
    · have ht : i.val * qubits d + j < inputQubits n d := by
        calc
          _ < i.val * qubits d + qubits d := Nat.add_lt_add_left hj _
          _ = (i.val+1) * qubits d := by rw [add_mul,one_mul]
          _ ≤ n * qubits d := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
      let t : Fin (inputQubits n d) := ⟨i.val * qubits d+j,ht⟩
      have hdv : (i.val * qubits d + j) / qubits d = i.val := by
        simpa [Nat.mul_comm,Nat.div_eq_of_lt hj] using Nat.mul_add_div hqpos i.val j
      have hmd : (i.val * qubits d + j) % qubits d = j := by
        simp [Nat.add_mod,Nat.mod_eq_of_lt hj]
      have he := congrFun hxy t
      simpa only [encodedWord,dif_neg hq,t,hdv,hmd] using he
    · have hd := Nat.le_pow_clog (by decide : 1 < 2) d
      have hp : 2 ^ qubits d ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hj)
      have hx : (x i).val < 2^j := (x i).isLt.trans_le (hd.trans hp)
      have hy : (y i).val < 2^j := (y i).isLt.trans_le (hd.trans hp)
      rw [Nat.testBit_eq_false_of_lt hx,Nat.testBit_eq_false_of_lt hy]

lemma encodingMatrix_isometry (n d : ℕ) :
    (encodingMatrix n d)ᴴ * encodingMatrix n d = 1 := by
  ext x y
  simp [encodingMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
    (encodedWord_injective n d).eq_iff,eq_comm]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_Encoding
-- END Solutions.Encoding

-- BEGIN Solutions.CircuitSemantics
section p2mFlat_Solutions_CircuitSemantics

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev Environment {a b : ℕ} (C : Circuit a b) :=
  {t : Fin C.wires // ∀ i, C.output i ≠ t}

def splitOutput {a b : ℕ} (C : Circuit a b) : Bits C.wires ≃ Bits b × (Environment C → Bool) :=
  Equiv.ofBijective (fun x => (fun i => x (C.output i),fun t => x t.val)) (by
    constructor
    · intro x y h
      funext t
      by_cases ht : ∃ i, C.output i = t
      · obtain ⟨i,rfl⟩ := ht
        exact congrFun (congrArg Prod.fst h) i
      · exact congrFun (congrArg Prod.snd h) ⟨t,by simpa only [not_exists] using ht⟩
    · rintro ⟨z,e⟩
      let x : Bits C.wires := fun t => if ht : ∃ i, C.output i = t then z ht.choose else
        e ⟨t,by simpa only [not_exists] using ht⟩
      refine ⟨x,?_⟩
      apply Prod.ext
      · funext i
        have hi : ∃ j, C.output j = C.output i := ⟨i,rfl⟩
        change x (C.output i) = z i
        simp only [x,dif_pos hi]
        congr 1
        exact C.output.injective hi.choose_spec
      · funext t
        have ht : ¬∃ i, C.output i = t.val := by simpa only [not_exists] using t.property
        change x t.val = e t
        simp only [x,dif_neg ht])

lemma splitOutput_apply {a b : ℕ} (C : Circuit a b) (x : Bits C.wires) :
    splitOutput C x = (fun i => x (C.output i),fun t => x t.val) := rfl

lemma discard_condition {a b : ℕ} (C : Circuit a b) (x y : Bits C.wires) (z z' : Bits b) :
    ((∀ i, x (C.output i) = z i) ∧ (∀ i, y (C.output i) = z' i) ∧
      (∀ t, (∀ i, C.output i ≠ t) → x t = y t)) ↔
    ((splitOutput C x).1 = z ∧ (splitOutput C y).1 = z' ∧
      (splitOutput C x).2 = (splitOutput C y).2) := by
  simp only [splitOutput_apply,Prod.fst,Prod.snd,funext_iff,Subtype.forall]

lemma discard_partialTrace {a b : ℕ} (C : Circuit a b) (Y : Op (Bits C.wires)) (z z' : Bits b) :
    discard C Y z z' = ∑ e : Environment C → Bool,
      Y ((splitOutput C).symm (z,e)) ((splitOutput C).symm (z',e)) := by
  let E := splitOutput C
  let F := fun x y : Bits C.wires =>
    if (E x).1=z ∧ (E y).1=z' ∧ (E x).2=(E y).2 then Y x y else 0
  have he : discard C Y z z' = ∑ x, ∑ y, F x y := by
    unfold discard
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    simp only [F,E,discard_condition]
  rw [he]
  have he' : (∑ x, ∑ y, F x y) = ∑ p : Bits b × (Environment C → Bool),
      ∑ q : Bits b × (Environment C → Bool),F (E.symm p) (E.symm q) := by
    calc
      _ = ∑ p : Bits b × (Environment C → Bool), ∑ y, F (E.symm p) y :=
        (E.symm.sum_comp (fun x => ∑ y, F x y)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p _
        exact (E.symm.sum_comp (fun y => F (E.symm p) y)).symm
  rw [he']
  simp [F,E.apply_symm_apply,Fintype.sum_prod_type,ite_and]
  rfl

lemma discard_posSemidef {a b : ℕ} (C : Circuit a b) {Y : Op (Bits C.wires)}
    (hY : Y.PosSemidef) : (discard C Y).PosSemidef := by
  have he : discard C Y = ∑ e : Environment C → Bool,
      Y.submatrix (fun z => (splitOutput C).symm (z,e)) (fun z => (splitOutput C).symm (z,e)) := by
    ext z z'
    simp only [Matrix.sum_apply,Matrix.submatrix_apply,discard_partialTrace]
  rw [he]
  exact Matrix.posSemidef_sum _ (fun e _ => hY.submatrix _)

lemma discard_trace {a b : ℕ} (C : Circuit a b) (Y : Op (Bits C.wires)) :
    (discard C Y).trace = Y.trace := by
  simp only [Matrix.trace,Matrix.diag,discard_partialTrace]
  calc
    _ = ∑ p : Bits b × (Environment C → Bool),Y ((splitOutput C).symm p) ((splitOutput C).symm p) :=
      (Fintype.sum_prod_type _).symm
    _ = _ := (splitOutput C).symm.sum_comp (fun x : Bits C.wires => Y x x)

/-- The basis embedding obtained by adjoining zero ancillas to the input. -/
def padInput {a b : ℕ} (C : Circuit a b) (y : Bits a) : Bits C.wires :=
  fun t => if ht : t.val < a then y ⟨t.val,ht⟩ else false

lemma padInput_injective {a b : ℕ} (C : Circuit a b) : Function.Injective (padInput C) := by
  intro x y h
  funext i
  have he := congrFun h (⟨i.val,lt_of_lt_of_le i.isLt C.input_fits⟩ : Fin C.wires)
  simpa only [padInput,dif_pos i.isLt] using he

lemma inputEmbedding_eq {a b : ℕ} (C : Circuit a b) (x : Bits C.wires) (y : Bits a) :
    inputEmbedding C x y = if x = padInput C y then 1 else 0 := by
  have he : ((∀ i : Fin a, x ⟨i.val,lt_of_lt_of_le i.isLt C.input_fits⟩ = y i) ∧
      (∀ i : Fin C.wires, a ≤ i.val → x i = false)) ↔ x = padInput C y := by
    constructor
    · intro h
      funext t
      by_cases ht : t.val < a
      · simpa only [padInput,dif_pos ht] using h.1 ⟨t.val,ht⟩
      · simpa only [padInput,dif_neg ht] using h.2 t (Nat.le_of_not_gt ht)
    · rintro rfl
      constructor
      · intro i; simp only [padInput,dif_pos i.isLt]
      · intro i hi; simp only [padInput,dif_neg (Nat.not_lt.mpr hi)]
  simp only [inputEmbedding,he]

lemma inputEmbedding_isometry {a b : ℕ} (C : Circuit a b) :
    (inputEmbedding C)ᴴ * inputEmbedding C = 1 := by
  ext x y
  simp [inputEmbedding_eq,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
    (padInput_injective C).eq_iff,eq_comm]

lemma circuitEmbedding_isometry {a b : ℕ} (C : Circuit a b) :
    (circuitUnitary C * inputEmbedding C)ᴴ * (circuitUnitary C * inputEmbedding C) = 1 := by
  have hU := (circuitUnitary_unitary C).1
  simp only [Matrix.star_eq_conjTranspose] at hU
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (circuitUnitary C)ᴴ (circuitUnitary C),hU,Matrix.one_mul,
    inputEmbedding_isometry]

lemma circuitChannel_trace {a b : ℕ} (C : Circuit a b) (X : Op (Bits a)) :
    (circuitChannel C X).trace = X.trace := by
  unfold circuitChannel
  rw [discard_trace,Matrix.trace_mul_cycle,circuitEmbedding_isometry,Matrix.one_mul]

lemma circuitChannel_posSemidef {a b : ℕ} (C : Circuit a b) {X : Op (Bits a)}
    (hX : X.PosSemidef) : (circuitChannel C X).PosSemidef := by
  unfold circuitChannel
  apply discard_posSemidef C
  exact hX.mul_mul_conjTranspose_same _


end RandomDimReduction.Channel
end
end p2mFlat_Solutions_CircuitSemantics
-- END Solutions.CircuitSemantics

-- BEGIN Solutions.TraceNormAlgebra
section p2mFlat_Solutions_TraceNormAlgebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate MatrixOrder ComplexOrder InnerProductSpace
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

-- Polar decomposition argument adapted from the accepted proof of
-- QAlgorithms.Papers.Independent.Frontier30.P28.trace_norm_contraction,
-- submission 19579248-7427-48d5-814b-812108f8c647.
lemma sqrt_square_psd {n : Type} [Fintype n] [DecidableEq n] {Q : Matrix n n ℂ} (hQ : Q.PosSemidef) :
    cfc Real.sqrt (Q * Q) = Q := by
  have hsa : IsSelfAdjoint Q := hQ.1.isSelfAdjoint
  have h1 : Q * Q = cfc (fun t : ℝ => t * t) Q := by
    rw [cfc_mul (fun t : ℝ => t) (fun t : ℝ => t) Q, cfc_id' ℝ Q]
  have hnn : (0 : Matrix n n ℂ) ≤ Q := Matrix.nonneg_iff_posSemidef.mpr hQ
  rw [h1, ← cfc_comp Real.sqrt (fun t : ℝ => t * t) Q]
  conv_rhs => rw [← cfc_id ℝ Q]
  apply cfc_congr
  intro t ht
  have : 0 ≤ t := spectrum_nonneg_of_nonneg hnn ht
  simp only [Function.comp, id]
  exact Real.sqrt_mul_self this

lemma sqrt_psd {n : Type} [Fintype n] [DecidableEq n] (Y : Matrix n n ℂ) :
    (cfc Real.sqrt Y).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef]
  exact cfc_nonneg (fun t _ => Real.sqrt_nonneg t)

lemma sqrt_gram_square {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    cfc Real.sqrt (Xᴴ * X) * cfc Real.sqrt (Xᴴ * X) = Xᴴ * X := by
  have hnn : (0 : Matrix n n ℂ) ≤ Xᴴ * X :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self X)
  rw [← cfc_mul Real.sqrt Real.sqrt (Xᴴ * X)]
  conv_rhs => rw [← cfc_id ℝ (Xᴴ * X)]
  apply cfc_congr
  intro t ht
  exact Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hnn ht)

lemma matrix_polar_decomposition {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    ∃ W : Matrix n n ℂ, Wᴴ * W = 1 ∧ X = W * cfc Real.sqrt (Xᴴ * X) := by
  set P := cfc Real.sqrt (Xᴴ * X) with hPdef
  have hP : P.PosSemidef := sqrt_psd _
  have hPP : P * P = Xᴴ * X := sqrt_gram_square X
  let a : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n := Matrix.toEuclideanLin P
  let b : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n := Matrix.toEuclideanLin X
  have hinner : ∀ v, ⟪a v, a v⟫_ℂ = ⟪b v, b v⟫_ℂ := by
    intro v
    simp only [a, b, Matrix.toEuclideanLin_apply, EuclideanSpace.inner_toLp_toLp]
    rw [dotProduct_comm, dotProduct_comm (X *ᵥ _)]
    rw [Matrix.star_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hP.1.eq, hPP]
  have hnorm : ∀ v, ‖a v‖ = ‖b v‖ := by
    intro v
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), @norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ,
      hinner]
  have hker : LinearMap.ker a ≤ LinearMap.ker b := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [← norm_eq_zero, ← hnorm, hv, norm_zero]
  let L0 : LinearMap.range a →ₗ[ℂ] EuclideanSpace ℂ n :=
    (LinearMap.ker a).liftQ b hker ∘ₗ a.quotKerEquivRange.symm.toLinearMap
  have hL0 : ∀ v, L0 ⟨a v, LinearMap.mem_range_self a v⟩ = b v := by
    intro v
    simp only [L0, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  let L : LinearMap.range a →ₗᵢ[ℂ] EuclideanSpace ℂ n :=
    { toLinearMap := L0
      norm_map' := by
        rintro ⟨s, v, rfl⟩
        rw [hL0, ← hnorm]
        rfl }
  let E := L.extend
  have hE : ∀ v, E (a v) = b v := by
    intro v
    have := L.extend_apply ⟨a v, LinearMap.mem_range_self a v⟩
    rw [this]
    exact hL0 v
  let W : Matrix n n ℂ := fun i j => (E (EuclideanSpace.single j 1)) i
  have hWv : ∀ v : EuclideanSpace ℂ n, W *ᵥ (WithLp.ofLp v) = WithLp.ofLp (E v) := by
    intro v
    have hv : v = ∑ j, v j • EuclideanSpace.single j (1 : ℂ) := by
      ext i; simp [EuclideanSpace.single_apply, Pi.single_apply]
    conv_rhs => rw [hv]
    ext i
    simp [Matrix.mulVec, dotProduct, W, map_sum, map_smul, mul_comm]
  refine ⟨W, ?_, ?_⟩
  · ext i j
    have := E.inner_map_map (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at this
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    rw [dotProduct] at this
    simp only [Pi.star_apply] at this
    rw [show (∑ k, star (W k i) * W k j) = ∑ k, (E (EuclideanSpace.single j 1)) k *
      star ((E (EuclideanSpace.single i 1)) k) from Finset.sum_congr rfl (fun k _ => mul_comm _ _)]
    rw [this]
    simp [dotProduct, Pi.single_apply, eq_comm]
  · ext i j
    have h1 := congrFun (hWv (WithLp.toLp 2 (fun k => P k j))) i
    have h2 := hE (EuclideanSpace.single j 1)
    have h3 : a (EuclideanSpace.single j 1) = WithLp.toLp 2 (fun k => P k j) := by
      ext k; simp [a, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, EuclideanSpace.single_apply]
    rw [h3] at h2
    rw [h2] at h1
    simp only [Matrix.mul_apply]
    simp only [Matrix.mulVec, dotProduct] at h1
    rw [h1]
    simp [b, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, EuclideanSpace.single_apply]


lemma unitary_diagonal_norm_le_one {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Op ι} (hU : Uᴴ * U = 1) (i : ι) : ‖U i i‖ ≤ 1 := by
  have hs (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
    rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have he := congrArg (fun A : Op ι => (A i i).re) hU
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply_eq,Complex.one_re,
    Complex.re_sum] at he
  have hi : ‖U i i‖ ^ 2 ≤ 1 := by
    calc
      _ = (star (U i i) * U i i).re := (hs _).symm
      _ ≤ ∑ j, (star (U j i) * U j i).re := by
        exact Finset.single_le_sum (s := Finset.univ) (f := fun j => (star (U j i) * U j i).re)
          (fun j _ => by rw [hs];positivity) (Finset.mem_univ i)
      _ = 1 := he
  nlinarith [norm_nonneg (U i i)]

lemma unitary_trace_psd_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    {U P : Op ι} (hU : Uᴴ * U = 1) (hP : P.PosSemidef) :
    ‖(U * P).trace‖ ≤ P.trace.re := by
  let Q := (hP.1.eigenvectorUnitary : Op ι)
  have hQ : Qᴴ * Q = 1 := Unitary.coe_star_mul_self hP.1.eigenvectorUnitary
  have hQ' : Q * Qᴴ = 1 := mul_eq_one_comm.mp hQ
  have hV : (Qᴴ * U * Q)ᴴ * (Qᴴ * U * Q) = 1 := by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    calc
      _ = Qᴴ * Uᴴ * (Q * Qᴴ) * U * Q := by simp only [Matrix.mul_assoc]
      _ = Qᴴ * (Uᴴ * U) * Q := by rw [hQ'];simp only [Matrix.mul_one,Matrix.mul_assoc]
      _ = 1 := by rw [hU,Matrix.mul_one,hQ]
  have hspec : P = Q * Matrix.diagonal (fun i => (hP.1.eigenvalues i : ℂ)) * Qᴴ := by
    exact hP.1.spectral_theorem
  have ht : (U * P).trace = ∑ i, (Qᴴ * U * Q) i i * (hP.1.eigenvalues i : ℂ) := by
    calc
      _ = (U * Q * Matrix.diagonal (fun i => (hP.1.eigenvalues i : ℂ)) * Qᴴ).trace := by
        conv_lhs => rw [hspec]
        simp only [Matrix.mul_assoc]
      _ = ((Qᴴ * U * Q) * Matrix.diagonal (fun i => (hP.1.eigenvalues i : ℂ))).trace := by
        rw [Matrix.trace_mul_cycle];simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.trace,Matrix.mul_diagonal,Matrix.diag]
  rw [ht]
  calc
    _ ≤ ∑ i, ‖(Qᴴ * U * Q) i i * (hP.1.eigenvalues i : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ i, hP.1.eigenvalues i := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hP.eigenvalues_nonneg i)]
      simpa using mul_le_mul_of_nonneg_right (unitary_diagonal_norm_le_one hV i)
        (hP.eigenvalues_nonneg i)
    _ = P.trace.re := by rw [hP.1.trace_eq_sum_eigenvalues,Complex.re_sum];simp

lemma traceNorm_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (A : Op ι) :
    0 ≤ QAlgorithms.traceNorm A := by
  exact (Complex.nonneg_iff.mp (sqrt_psd (Aᴴ * A)).trace_nonneg).1

lemma unitary_trace_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Op ι} (hU : Uᴴ * U = 1) (A : Op ι) :
    ‖(U * A).trace‖ ≤ QAlgorithms.traceNorm A := by
  obtain ⟨W,hW,hA⟩ := matrix_polar_decomposition A
  have hUW : (U*W)ᴴ * (U*W) = 1 := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U,hU,Matrix.one_mul,hW]
  conv_lhs => rw [hA,← Matrix.mul_assoc]
  exact unitary_trace_psd_bound hUW (sqrt_psd _)

lemma traceNorm_add_le {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Op ι) :
    QAlgorithms.traceNorm (A+B) ≤ QAlgorithms.traceNorm A + QAlgorithms.traceNorm B := by
  obtain ⟨W,hW,hAB⟩ := matrix_polar_decomposition (A+B)
  have he : Wᴴ * (A+B) = cfc Real.sqrt ((A+B)ᴴ * (A+B)) := by
    have h := congrArg (fun Z => Wᴴ * Z) hAB
    simpa only [← Matrix.mul_assoc,hW,Matrix.one_mul] using h
  have hW' : (Wᴴ)ᴴ * Wᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose];exact mul_eq_one_comm.mp hW
  calc
    _ = (Wᴴ * (A+B)).trace.re := by rw [he];rfl
    _ ≤ ‖(Wᴴ * (A+B)).trace‖ := Complex.re_le_norm _
    _ ≤ ‖(Wᴴ * A).trace‖ + ‖(Wᴴ * B).trace‖ := by rw [Matrix.mul_add,Matrix.trace_add];exact norm_add_le _ _
    _ ≤ _ := add_le_add (unitary_trace_bound hW' A) (unitary_trace_bound hW' B)

lemma rankOne_trace {ι : Type} [Fintype ι] (x : ι → ℂ) : (Matrix.vecMulVec x (star x)).trace = star x ⬝ᵥ x := by
  simp [Matrix.trace, Matrix.vecMulVec_apply, dotProduct, mul_comm]

lemma matrix_singular_decomposition {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ∃ (σ : ι → ℝ) (v u : ι → ι → ℂ), (∀ k, 0 ≤ σ k) ∧
    (∀ k, (Matrix.vecMulVec (v k) (star (v k))).trace.re = 1) ∧
    (∀ k, (Matrix.vecMulVec (u k) (star (u k))).trace.re = 1) ∧
    A = ∑ k, (σ k : ℂ) • Matrix.vecMulVec (v k) (star (u k)) ∧
    (cfc Real.sqrt (Aᴴ * A)).trace.re = ∑ k, σ k := by
  obtain ⟨W, hW, hpol⟩ := matrix_polar_decomposition A
  set Ab := cfc Real.sqrt (Aᴴ * A) with hAb
  have hAbp : Ab.PosSemidef := sqrt_psd _
  obtain ⟨Q, σ, hQQ, hσ0, hspec, htr⟩ : ∃ (Q : Matrix ι ι ℂ) (σ : ι → ℝ), star Q * Q = 1 ∧
      (∀ k, 0 ≤ σ k) ∧ Ab = Q * Matrix.diagonal (fun k => (σ k : ℂ)) * star Q ∧
      Ab.trace.re = ∑ k, σ k := by
    have hH := hAbp.1
    refine ⟨(hH.eigenvectorUnitary : Matrix ι ι ℂ), hH.eigenvalues,
      Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2, hAbp.eigenvalues_nonneg, ?_, ?_⟩
    · have := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at this
      exact this
    · rw [hH.trace_eq_sum_eigenvalues, Complex.re_sum]; simp
  set u : ι → ι → ℂ := fun k i => Q i k
  have hu : ∀ k, star (u k) ⬝ᵥ u k = 1 := by
    intro k
    have := congrFun (congrFun hQQ k) k
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at this
    rw [← this]
    simp [dotProduct, u]
  have hAb_sum : Ab = ∑ k, (σ k : ℂ) • Matrix.vecMulVec (u k) (star (u k)) := by
    rw [hspec]
    ext i j
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, u,
      Matrix.star_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  refine ⟨σ, fun k => W *ᵥ u k, u, hσ0, ?_, ?_, ?_, htr⟩
  · intro k
    rw [rankOne_trace, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.star_eq_conjTranspose, show star W * W = 1 from hW, Matrix.one_mulVec, hu]
    simp
  · intro k; rw [rankOne_trace, hu]; simp
  · rw [hpol, hAb_sum, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.mul_vecMulVec]


lemma unitVector_entry_norm_le_one {ι : Type} [Fintype ι] (v : ι → ℂ)
    (hv : (Matrix.vecMulVec v (star v)).trace.re = 1) (i : ι) : ‖v i‖ ≤ 1 := by
  have hs (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have ht : ∑ j, ‖v j‖ ^ 2 = 1 := by
    simpa only [Matrix.trace,Matrix.diag,Matrix.vecMulVec_apply,Complex.re_sum,Pi.star_apply,hs] using hv
  have hi : ‖v i‖ ^ 2 ≤ 1 := by
    rw [← ht]
    exact Finset.single_le_sum (s:=Finset.univ) (f:=fun j => ‖v j‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [norm_nonneg (v i)]

lemma traceNorm_entry_bound {ι : Type} [Fintype ι] [DecidableEq ι] (A : Op ι) (i j : ι) :
    ‖A i j‖ ≤ QAlgorithms.traceNorm A := by
  obtain ⟨σ,v,u,hσ,hv,hu,hA,htn⟩ := matrix_singular_decomposition A
  conv_lhs => rw [hA]
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.star_apply,smul_eq_mul]
  calc
    _ ≤ ∑ k, ‖(σ k : ℂ) * (v k i * star (u k j))‖ := norm_sum_le _ _
    _ ≤ ∑ k, σ k := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hσ k)]
      have hv' := unitVector_entry_norm_le_one (v k) (hv k) i
      have hu' := unitVector_entry_norm_le_one (u k) (hu k) j
      have hprod : ‖v k i‖ * ‖u k j‖ ≤ 1 := by nlinarith [norm_nonneg (v k i),norm_nonneg (u k j)]
      simpa using mul_le_mul_of_nonneg_left hprod (hσ k)
    _ = _ := htn.symm

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TraceNormAlgebra
-- END Solutions.TraceNormAlgebra

-- BEGIN Solutions.MatrixConjugation
section p2mFlat_Solutions_MatrixConjugation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma conjugation_cancel {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    (U : Matrix b a ℂ) (hU : Uᴴ * U = 1) (X : Op a) :
    Uᴴ * (U * X * Uᴴ) * U = X := by
  calc
    _ = (Uᴴ * U) * X * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [hU]; simp only [Matrix.one_mul, Matrix.mul_one]

def rectangularConjugation {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (U : Matrix b a ℂ) (hL : U * Uᴴ = 1) (hR : Uᴴ * U = 1) : Op a ≃⋆ₐ[ℂ] Op b where
  toFun X := U * X * Uᴴ
  invFun Y := Uᴴ * Y * U
  left_inv := conjugation_cancel U hR
  right_inv Y := by
    have h := conjugation_cancel Uᴴ (by simpa using hL) Y
    simpa only [Matrix.conjTranspose_conjTranspose] using h
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_mul' X Y := by
    calc
      _ = U * X * (Uᴴ * U) * Y * Uᴴ := by
        rw [hR]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  map_smul' c X := by simp only [Matrix.mul_smul, Matrix.smul_mul]
  map_star' X := by
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

def schurConjugation {n d : ℕ} {κ : SpechtModel n} (S : SchurTransform κ d) :
    Op (Word n d) ≃⋆ₐ[ℂ] Op (SchurIndex n d) :=
  rectangularConjugation S.U S.left_unitary S.right_unitary

lemma schurConjugation_apply {n d : ℕ} {κ : SpechtModel n} (S : SchurTransform κ d)
    (X : Op (Word n d)) : schurConjugation S X = S.U * X * S.Uᴴ := rfl

lemma schurConjugation_symm_apply {n d : ℕ} {κ : SpechtModel n} (S : SchurTransform κ d)
    (Y : Op (SchurIndex n d)) : (schurConjugation S).symm Y = S.Uᴴ * Y * S.U := rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_MatrixConjugation
-- END Solutions.MatrixConjugation

-- BEGIN Solutions.TraceNormMaps
section p2mFlat_Solutions_TraceNormMaps

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate MatrixOrder ComplexOrder Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def isometryConjugation {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    (V : Matrix b a ℂ) (hV : Vᴴ * V = 1) : Op a →⋆ₙₐ[ℂ] Op b where
  toFun X := V * X * Vᴴ
  map_zero' := by simp
  map_add' X Y := by simp only [Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by simp only [Matrix.mul_smul,Matrix.smul_mul,MonoidHom.id_apply]
  map_mul' X Y := by
    calc
      _ = V * X * (Vᴴ * V) * Y * Vᴴ := by rw [hV];simp only [Matrix.mul_one,Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  map_star' X := by simp only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

lemma isometryConjugation_cfc_sqrt {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] (V : Matrix b a ℂ) (hV : Vᴴ * V = 1) (A : Op a) (hA : A.IsHermitian) :
    V * cfc Real.sqrt A * Vᴴ = cfc Real.sqrt (V * A * Vᴴ) := by
  let F := isometryConjugation V hV
  have hc : Continuous F := by change Continuous (fun X : Op a => V*X*Vᴴ);fun_prop
  have hFA : (F A).IsHermitian := by
    change (V*A*Vᴴ)ᴴ = V*A*Vᴴ
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hA.eq,Matrix.mul_assoc]
  have h := NonUnitalStarAlgHomClass.map_cfcₙ (S := ℂ) F Real.sqrt A
    (by fun_prop) (by simp) hc hA hFA
  simp only [cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)] at h
  change V * cfc Real.sqrt A * Vᴴ = cfc Real.sqrt (V * A * Vᴴ) at h
  exact h

lemma traceNorm_isometry {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] (V : Matrix b a ℂ) (hV : Vᴴ * V = 1) (A : Op a) :
    QAlgorithms.traceNorm (V*A*Vᴴ) = QAlgorithms.traceNorm A := by
  have he : (V*A*Vᴴ)ᴴ * (V*A*Vᴴ) = V*(Aᴴ*A)*Vᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V,hV,Matrix.one_mul]
  unfold QAlgorithms.traceNorm
  rw [he,← isometryConjugation_cfc_sqrt V hV _ (Matrix.isHermitian_conjTranspose_mul_self A),
    Matrix.trace_mul_cycle,hV,Matrix.one_mul]

lemma traceNorm_reindex {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] (e : a ≃ b) (A : Op a) :
    QAlgorithms.traceNorm (Matrix.reindex e e A) = QAlgorithms.traceNorm A := by
  let F := reindexStarAlgEquiv e
  have hc : Continuous F := by
    change Continuous (fun A : Op a => Matrix.reindex e e A)
    fun_prop
  have hA := Matrix.isHermitian_conjTranspose_mul_self A
  have hFA : (F (Aᴴ*A)).IsHermitian := by
    change (Matrix.reindex e e (Aᴴ*A)).IsHermitian
    change (Matrix.reindex e e (Aᴴ*A))ᴴ = Matrix.reindex e e (Aᴴ*A)
    rw [Matrix.conjTranspose_reindex,hA.eq]
  have h := StarAlgHomClass.map_cfc (S := ℂ) F Real.sqrt (Aᴴ*A)
    (by fun_prop) hc hA hFA
  change Matrix.reindex e e (cfc Real.sqrt (Aᴴ*A)) =
    cfc Real.sqrt (Matrix.reindex e e (Aᴴ*A)) at h
  have he : (Matrix.reindex e e A)ᴴ * Matrix.reindex e e A = Matrix.reindex e e (Aᴴ*A) := by
    rw [Matrix.conjTranspose_reindex,reindex_mul]
  unfold QAlgorithms.traceNorm
  rw [he,← h]
  change (∑ i : b, (cfc Real.sqrt (Aᴴ*A)) (e.symm i) (e.symm i)).re =
    (∑ i : a, (cfc Real.sqrt (Aᴴ*A)) i i).re
  exact congrArg Complex.re (e.symm.sum_comp (fun i : a => (cfc Real.sqrt (Aᴴ*A)) i i))

lemma trace_reindex {a b : Type} [Fintype a] [Fintype b] (e : a ≃ b) (A : Op a) :
    (Matrix.reindex e e A).trace = A.trace := by
  exact e.symm.sum_comp (fun i : a => A i i)

lemma traceNorm_positive_TP_contraction {a b : Type} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] [Nonempty a] [Nonempty b]
    (T : Op a →ₗ[ℂ] Op b) (hpos : ∀ X, X.PosSemidef → (T X).PosSemidef)
    (htp : ∀ X, (T X).trace = X.trace) (X : Op a) :
    QAlgorithms.traceNorm (T X) ≤ QAlgorithms.traceNorm X := by
  let ea := Fintype.equivFin a
  let eb := Fintype.equivFin b
  let Fa := Matrix.reindexLinearEquiv ℂ ℂ ea ea
  let Fb := Matrix.reindexLinearEquiv ℂ ℂ eb eb
  let T' := Fb.toLinearMap.comp (T.comp Fa.symm.toLinearMap)
  have hp : ∀ A : Op (Fin (Fintype.card a)), A.PosSemidef → (T' A).PosSemidef := by
    intro A hA
    change (Matrix.reindex eb eb (T (Matrix.reindex ea.symm ea.symm A))).PosSemidef
    exact (hpos _ (hA.submatrix ea)).submatrix eb.symm
  have ht : ∀ A : Op (Fin (Fintype.card a)), (T' A).trace = A.trace := by
    intro A
    change (Matrix.reindex eb eb (T (Matrix.reindex ea.symm ea.symm A))).trace = A.trace
    rw [trace_reindex,htp,trace_reindex]
  have h := (QAlgorithms.Papers.Independent.Frontier30.P28.trace_norm_contraction
    (Fintype.card a) (Fintype.card b) Fintype.card_pos Fintype.card_pos T' hp ht).2 (Fa X)
  change QAlgorithms.traceNorm (Fb (T (Fa.symm (Fa X)))) ≤ QAlgorithms.traceNorm (Fa X) at h
  rw [Fa.symm_apply_apply] at h
  change QAlgorithms.traceNorm (Matrix.reindex eb eb (T X)) ≤
    QAlgorithms.traceNorm (Matrix.reindex ea ea X) at h
  simpa only [traceNorm_reindex] using h

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TraceNormMaps
-- END Solutions.TraceNormMaps

-- BEGIN Solutions.DiamondAlgebra
section p2mFlat_Solutions_DiamondAlgebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma diamond_le_iff {a b : Type} [Fintype a] [Fintype b] (f : Op a → Op b) (B : ℝ≥0∞) :
    diamond f ≤ B ↔ ∀ Y : Op (a×a), QAlgorithms.traceNorm Y ≤ 1 →
      ENNReal.ofReal (QAlgorithms.traceNorm (stabilize f Y)) ≤ B := by
  simp only [diamond,iSup_le_iff]

lemma diamond_zero {a b : Type} [Fintype a] [Fintype b] :
    diamond (fun _ : Op a => (0 : Op b)) = 0 := by
  have hz (Y : Op (a×a)) : stabilize (fun _ : Op a => (0 : Op b)) Y = 0 := rfl
  simp only [diamond,hz]
  simp [QAlgorithms.traceNorm]

lemma diamond_add_le {a b : Type} [Fintype a] [Fintype b] (f g : Op a → Op b) :
    diamond (fun X => f X + g X) ≤ diamond f + diamond g := by
  apply (diamond_le_iff _ _).mpr
  intro Y hY
  have he : stabilize (fun X => f X + g X) Y = stabilize f Y + stabilize g Y := rfl
  rw [he]
  calc
    _ ≤ ENNReal.ofReal (QAlgorithms.traceNorm (stabilize f Y) + QAlgorithms.traceNorm (stabilize g Y)) :=
      ENNReal.ofReal_le_ofReal (traceNorm_add_le _ _)
    _ = ENNReal.ofReal (QAlgorithms.traceNorm (stabilize f Y)) +
        ENNReal.ofReal (QAlgorithms.traceNorm (stabilize g Y)) :=
      ENNReal.ofReal_add (traceNorm_nonneg _) (traceNorm_nonneg _)
    _ ≤ _ := add_le_add ((diamond_le_iff f _).mp le_rfl Y hY)
      ((diamond_le_iff g _).mp le_rfl Y hY)

def stabilizedLinearMap {a b r : Type} [Fintype a] [Fintype b]
    (T : Op a →ₗ[ℂ] Op b) : Op (r×a) →ₗ[ℂ] Op (r×b) where
  toFun := stabilize T
  map_add' X Y := by ext i j;exact congrFun (congrFun (T.map_add _ _) i.2) j.2
  map_smul' c X := by ext i j;exact congrFun (congrFun (T.map_smul c _) i.2) j.2

lemma stabilizedLinearMap_trace {a b r : Type} [Fintype a] [Fintype b] [Fintype r]
    (T : Op a →ₗ[ℂ] Op b) (htp : ∀ X, (T X).trace = X.trace) (Y : Op (r×a)) :
    (stabilizedLinearMap (r:=r) T Y).trace = Y.trace := by
  change (∑ i : r×b,T (fun x y => Y (i.1,x) (i.1,y)) i.2 i.2) = ∑ i : r×a,Y i i
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  exact htp (fun x y => Y (i,x) (i,y))

lemma stabilizedLinearMap_posSemidef {a b r : Type} [Fintype a] [Fintype b] [Fintype r]
    (T : Op a →ₗ[ℂ] Op b) (hcp : QAlgorithms.Entanglement.IsCompletelyPositive T)
    (Y : Op (r×a)) (hY : Y.PosSemidef) :
    (stabilizedLinearMap (r:=r) T Y).PosSemidef := by
  let e := Fintype.equivFin r
  let f : Fin (Fintype.card r) × a → r × a := fun p => (e.symm p.1,p.2)
  let g : r × b → Fin (Fintype.card r) × b := fun p => (e p.1,p.2)
  have h := hcp (Fintype.card r) (Y.submatrix f f) (hY.submatrix f)
  have h' := h.submatrix g
  convert h' using 1
  ext i j
  change T (fun x y => Y (i.1,x) (j.1,y)) i.2 j.2 =
    T (fun x y => Y (e.symm (e i.1),x) (e.symm (e j.1),y)) i.2 j.2
  simp only [e.symm_apply_apply]

lemma diamond_postcompose_channel {a b c : Type} [Fintype a] [Fintype b] [Fintype c]
    [Nonempty a] [Nonempty b] [Nonempty c]
    (T : Op b →ₗ[ℂ] Op c) (hT : WildeQIT.EntBreaking.IsQuantumChannel T) (f : Op a → Op b) :
    diamond (fun X => T (f X)) ≤ diamond f := by
  apply (diamond_le_iff _ _).mpr
  intro Y hY
  have he : stabilize (fun X => T (f X)) Y =
      stabilizedLinearMap (r:=a) T (stabilize f Y) := rfl
  rw [he]
  calc
    _ ≤ ENNReal.ofReal (QAlgorithms.traceNorm (stabilize f Y)) :=
      ENNReal.ofReal_le_ofReal (traceNorm_positive_TP_contraction
        (stabilizedLinearMap (r:=a) T)
        (stabilizedLinearMap_posSemidef T hT.1)
        (stabilizedLinearMap_trace T hT.2) _)
    _ ≤ diamond f := (diamond_le_iff f _).mp le_rfl Y hY

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_DiamondAlgebra
-- END Solutions.DiamondAlgebra

-- BEGIN Solutions.KrausChannels
section p2mFlat_Solutions_KrausChannels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def sandwichLinearMap {a b : Type} [Fintype a] (V : Matrix b a ℂ) : Op a →ₗ[ℂ] Op b where
  toFun X := V*X*Vᴴ
  map_add' X Y := by simp only [Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by simp only [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

lemma stabilize_sandwich {a b r : Type} [Fintype a] [Fintype r] [DecidableEq r]
    (V : Matrix b a ℂ) (Y : Op (r×a)) :
    stabilize (sandwichLinearMap V) Y =
      Matrix.kronecker (1 : Op r) V * Y * (Matrix.kronecker (1 : Op r) V)ᴴ := by
  ext i j
  simp only [stabilize,sandwichLinearMap,LinearMap.coe_mk,AddHom.coe_mk,
    Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.kronecker,Matrix.kroneckerMap_apply,
    Matrix.one_apply,Fintype.sum_prod_type]
  have hstar (p : Prop) [Decidable p] (z : ℂ) :
      starRingEnd ℂ (if p then z else 0) = if p then starRingEnd ℂ z else 0 := by
    split_ifs <;> simp
  simp [hstar,ite_mul,mul_ite,Finset.mul_sum,Finset.sum_mul,eq_comm]

lemma sandwichLinearMap_CP {a b : Type} [Fintype a] [Fintype b] (V : Matrix b a ℂ) :
    QAlgorithms.Entanglement.IsCompletelyPositive (sandwichLinearMap V) := by
  intro r X hX
  change (stabilize (sandwichLinearMap V) X).PosSemidef
  rw [stabilize_sandwich]
  exact hX.mul_mul_conjTranspose_same _

def krausLinearMap {a b e : Type} [Fintype a] [Fintype b] [Fintype e]
    (V : e → Matrix b a ℂ) : Op a →ₗ[ℂ] Op b := ∑ i, sandwichLinearMap (V i)

lemma krausLinearMap_CP {a b e : Type} [Fintype a] [Fintype b] [Fintype e]
    (V : e → Matrix b a ℂ) : QAlgorithms.Entanglement.IsCompletelyPositive (krausLinearMap V) := by
  intro r X hX
  have he : QAlgorithms.idTensorSuperop (krausLinearMap V) X =
      ∑ i, QAlgorithms.idTensorSuperop (sandwichLinearMap (V i)) X := by
    ext p q
    simp only [QAlgorithms.idTensorSuperop,krausLinearMap,LinearMap.sum_apply,Matrix.sum_apply,
      Finset.sum_apply,Matrix.of_apply]
  rw [he]
  exact Matrix.posSemidef_sum _ (fun i _ => sandwichLinearMap_CP (V i) r X hX)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_KrausChannels
-- END Solutions.KrausChannels

-- BEGIN Solutions.CircuitChannels
section p2mFlat_Solutions_CircuitChannels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def circuitKraus {a b : ℕ} (C : Circuit a b) (e : Environment C → Bool) :
    Matrix (Bits b) (Bits a) ℂ :=
  (circuitUnitary C * inputEmbedding C).submatrix (fun z => (splitOutput C).symm (z,e)) id

lemma circuitChannel_kraus {a b : ℕ} (C : Circuit a b) (X : Op (Bits a)) :
    circuitChannel C X = ∑ e : Environment C → Bool,circuitKraus C e * X * (circuitKraus C e)ᴴ := by
  ext z z'
  simp only [circuitChannel,discard_partialTrace,circuitKraus,Matrix.sum_apply,
    Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq]

lemma circuitChannel_eq_krausLinearMap {a b : ℕ} (C : Circuit a b) :
    circuitChannel C = krausLinearMap (circuitKraus C) := by
  funext X
  simp only [circuitChannel_kraus,krausLinearMap,LinearMap.sum_apply,sandwichLinearMap,
    LinearMap.coe_mk,AddHom.coe_mk]

def circuitLinearMap {a b : ℕ} (C : Circuit a b) : Op (Bits a) →ₗ[ℂ] Op (Bits b) :=
  krausLinearMap (circuitKraus C)

lemma circuitLinearMap_apply {a b : ℕ} (C : Circuit a b) (X : Op (Bits a)) :
    circuitLinearMap C X = circuitChannel C X := by
  exact congrFun (circuitChannel_eq_krausLinearMap C).symm X

lemma circuit_isQuantumChannel {a b : ℕ} (C : Circuit a b) :
    WildeQIT.EntBreaking.IsQuantumChannel (circuitLinearMap C) := by
  exact ⟨krausLinearMap_CP (circuitKraus C),fun X => by rw [circuitLinearMap_apply,circuitChannel_trace]⟩

lemma circuit_stabilize_traceNorm_contraction {a b : ℕ} {r : Type} [Fintype r] [Nonempty r]
    (C : Circuit a b) (X : Op (r×Bits a)) :
    QAlgorithms.traceNorm (stabilize (circuitChannel C) X) ≤ QAlgorithms.traceNorm X := by
  have he : stabilize (circuitChannel C) X = stabilizedLinearMap (r:=r) (circuitLinearMap C) X := by
    ext i j
    exact (circuitLinearMap_apply C _).symm |> congrArg (fun A => A i.2 j.2)
  rw [he]
  exact traceNorm_positive_TP_contraction _
    (stabilizedLinearMap_posSemidef _ (circuit_isQuantumChannel C).1)
    (stabilizedLinearMap_trace _ (circuit_isQuantumChannel C).2) _

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_CircuitChannels
-- END Solutions.CircuitChannels

-- BEGIN Solutions.CircuitComposition
section p2mFlat_Solutions_CircuitComposition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def mapGate {w v : ℕ} (e : Fin w ↪ Fin v) : Gate w → Gate v
  | .one i U => .one (e i) U
  | .two i j hij U => .two (e i) (e j) (fun h => hij (e.injective h)) U

def firstCircuitWire {a b c : ℕ} (C : Circuit a b) (D : Circuit b c) :
    Fin C.wires ↪ Fin (C.wires+D.wires) :=
  ⟨fun i => ⟨i.val,by omega⟩,fun i j h => Fin.ext (congrArg (fun x : Fin (C.wires+D.wires) => x.val) h)⟩

def secondCircuitWire {a b c : ℕ} (C : Circuit a b) (D : Circuit b c) :
    Fin D.wires ↪ Fin (C.wires+D.wires) where
  toFun i := if hi : i.val < b then
      ⟨(C.output ⟨i.val,hi⟩).val,by have h := (C.output ⟨i.val,hi⟩).isLt;omega⟩
    else ⟨C.wires+i.val,by omega⟩
  inj' := by
    intro i j h
    by_cases hi : i.val < b <;> by_cases hj : j.val < b
    · simp only [dif_pos hi,dif_pos hj] at h
      have he : C.output ⟨i.val,hi⟩ = C.output ⟨j.val,hj⟩ := Fin.ext (congrArg (fun x : Fin (C.wires+D.wires) => x.val) h)
      exact Fin.ext (congrArg (fun x : Fin b => x.val) (C.output.injective he))
    · simp only [dif_pos hi,dif_neg hj] at h
      have he := congrArg Fin.val h
      have ht := (C.output ⟨i.val,hi⟩).isLt
      simp only at he
      omega
    · simp only [dif_neg hi,dif_pos hj] at h
      have he := congrArg Fin.val h
      have ht := (C.output ⟨j.val,hj⟩).isLt
      simp only at he
      omega
    · simp only [dif_neg hi,dif_neg hj] at h
      apply Fin.ext
      have he := congrArg Fin.val h
      simp only at he
      omega

/-- Run C, retaining its environment, and then D on C's output plus fresh ancillas. -/
def composeCircuit {a b c : ℕ} (C : Circuit a b) (D : Circuit b c) : Circuit a c where
  wires := C.wires+D.wires
  input_fits := by have h := C.input_fits;omega
  output := D.output.trans (secondCircuitWire C D)
  gates := C.gates.map (mapGate (firstCircuitWire C D)) ++
    D.gates.map (mapGate (secondCircuitWire C D))

lemma composeCircuit_size {a b c : ℕ} (C : Circuit a b) (D : Circuit b c) :
    circuitSize (composeCircuit C D) = circuitSize C + circuitSize D := by
  simp only [circuitSize,composeCircuit,List.length_append,List.length_map]
  omega

lemma secondCircuitWire_input {a b c : ℕ} (C : Circuit a b) (D : Circuit b c) (i : Fin b) :
    secondCircuitWire C D ⟨i.val,lt_of_lt_of_le i.isLt D.input_fits⟩ = firstCircuitWire C D (C.output i) := by
  simp only [secondCircuitWire,Function.Embedding.coeFn_mk,dif_pos i.isLt,firstCircuitWire]

lemma secondCircuitWire_ancilla {a b c : ℕ} (C : Circuit a b) (D : Circuit b c)
    (i : Fin D.wires) (hi : b ≤ i.val) :
    (secondCircuitWire C D i).val = C.wires+i.val := by
  simp only [secondCircuitWire,Function.Embedding.coeFn_mk,dif_neg (Nat.not_lt.mpr hi)]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_CircuitComposition
-- END Solutions.CircuitComposition

-- BEGIN Solutions.CircuitLifting
section p2mFlat_Solutions_CircuitLifting

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def embeddingCircuit {w v : ℕ} (e : Fin w ↪ Fin v) : Circuit 0 w where
  wires := v
  input_fits := Nat.zero_le v
  output := e
  gates := []

abbrev Unselected {w v : ℕ} (e : Fin w ↪ Fin v) := {t : Fin v // ∀ i, e i ≠ t}

def splitSelected {w v : ℕ} (e : Fin w ↪ Fin v) :
    Bits v ≃ Bits w × (Unselected e → Bool) := splitOutput (embeddingCircuit e)

lemma splitSelected_apply {w v : ℕ} (e : Fin w ↪ Fin v) (x : Bits v) :
    splitSelected e x = (fun i => x (e i),fun t => x t.val) := rfl

def liftWireMatrix {w v : ℕ} (e : Fin w ↪ Fin v) (A : Op (Bits w)) : Op (Bits v) :=
  Matrix.reindex (splitSelected e).symm (splitSelected e).symm
    (Matrix.kronecker A (1 : Op (Unselected e → Bool)))

lemma liftWireMatrix_apply {w v : ℕ} (e : Fin w ↪ Fin v) (A : Op (Bits w)) (x y : Bits v) :
    liftWireMatrix e A x y =
      if (fun t : Unselected e => x t.val) = (fun t : Unselected e => y t.val)
        then A (fun i => x (e i)) (fun i => y (e i)) else 0 := by
  simp only [liftWireMatrix,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm,
    splitSelected_apply,Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.one_apply]
  split_ifs <;> simp

lemma liftWireMatrix_one {w v : ℕ} (e : Fin w ↪ Fin v) :
    liftWireMatrix e (1 : Op (Bits w)) = 1 := by
  unfold liftWireMatrix
  simp only [Matrix.kronecker]
  rw [Matrix.one_kronecker_one]
  exact reindex_one _

lemma liftWireMatrix_mul {w v : ℕ} (e : Fin w ↪ Fin v) (A B : Op (Bits w)) :
    liftWireMatrix e (A*B) = liftWireMatrix e A * liftWireMatrix e B := by
  unfold liftWireMatrix
  rw [reindex_mul]
  simp only [Matrix.kronecker]
  rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]

lemma liftWireMatrix_one_gate {w v : ℕ} (e : Fin w ↪ Fin v) (i : Fin w)
    (U : Matrix.unitaryGroup Bool ℂ) :
    gateMatrix (mapGate e (.one i U)) = liftWireMatrix e (gateMatrix (.one i U)) := by
  ext x y
  have he : (∀ t, t ≠ e i → x t = y t) ↔
      (∀ j, j ≠ i → x (e j) = y (e j)) ∧
      (fun t : Unselected e => x t.val) = (fun t : Unselected e => y t.val) := by
    constructor
    · intro h
      refine ⟨fun j hji => h (e j) (fun hj => hji (e.injective hj)),?_⟩
      funext t
      exact h t.val (Ne.symm (t.property i))
    · rintro ⟨hs,hu⟩ t ht
      by_cases h : ∃ j, e j = t
      · obtain ⟨j,rfl⟩ := h
        exact hs j (fun hji => ht (congrArg e hji))
      · exact congrFun hu ⟨t,by simpa only [not_exists] using h⟩
  simp only [mapGate,gateMatrix,liftWireMatrix_apply,he]
  split_ifs <;> simp_all

lemma liftWireMatrix_two_gate {w v : ℕ} (e : Fin w ↪ Fin v) (i j : Fin w) (hij : i ≠ j)
    (U : Matrix.unitaryGroup (Bool×Bool) ℂ) :
    gateMatrix (mapGate e (.two i j hij U)) = liftWireMatrix e (gateMatrix (.two i j hij U)) := by
  ext x y
  have he : (∀ t, t ≠ e i → t ≠ e j → x t = y t) ↔
      (∀ l, l ≠ i → l ≠ j → x (e l) = y (e l)) ∧
      (fun t : Unselected e => x t.val) = (fun t : Unselected e => y t.val) := by
    constructor
    · intro h
      refine ⟨fun l hli hlj => h (e l) (fun hl => hli (e.injective hl)) (fun hl => hlj (e.injective hl)),?_⟩
      funext t
      exact h t.val (Ne.symm (t.property i)) (Ne.symm (t.property j))
    · rintro ⟨hs,hu⟩ t hti htj
      by_cases h : ∃ l, e l = t
      · obtain ⟨l,rfl⟩ := h
        exact hs l (fun hli => hti (congrArg e hli)) (fun hlj => htj (congrArg e hlj))
      · exact congrFun hu ⟨t,by simpa only [not_exists] using h⟩
  simp only [mapGate,gateMatrix,liftWireMatrix_apply,he]
  split_ifs <;> simp_all

lemma liftWireMatrix_gate {w v : ℕ} (e : Fin w ↪ Fin v) (g : Gate w) :
    gateMatrix (mapGate e g) = liftWireMatrix e (gateMatrix g) := by
  cases g with
  | one i U => exact liftWireMatrix_one_gate e i U
  | two i j hij U => exact liftWireMatrix_two_gate e i j hij U

lemma foldl_gateMatrix_mul {w : ℕ} (gs : List (Gate w)) (V : Op (Bits w)) :
    gs.foldl (fun U g => gateMatrix g * U) V =
      gs.foldl (fun U g => gateMatrix g * U) 1 * V := by
  induction gs generalizing V with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons]
    calc
      _ = gs.foldl (fun U g => gateMatrix g * U) 1 * (gateMatrix g * V) := ih _
      _ = (gs.foldl (fun U g => gateMatrix g * U) 1 * (gateMatrix g * 1)) * V := by
        simp only [Matrix.mul_one,Matrix.mul_assoc]
      _ = _ := congrArg (fun A : Op (Bits w) => A*V) (ih (gateMatrix g*1)).symm

lemma foldl_mapGate_lift {w v : ℕ} (e : Fin w ↪ Fin v) (gs : List (Gate w)) (V : Op (Bits w)) :
    (gs.map (mapGate e)).foldl (fun U g => gateMatrix g * U) (liftWireMatrix e V) =
      liftWireMatrix e (gs.foldl (fun U g => gateMatrix g * U) V) := by
  induction gs generalizing V with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons,List.foldl_cons,liftWireMatrix_gate,← liftWireMatrix_mul]
    exact ih _

lemma foldl_mapGate_one {w v : ℕ} (e : Fin w ↪ Fin v) (gs : List (Gate w)) :
    (gs.map (mapGate e)).foldl (fun U g => gateMatrix g * U) 1 =
      liftWireMatrix e (gs.foldl (fun U g => gateMatrix g * U) 1) := by
  have h := foldl_mapGate_lift e gs 1
  simpa only [liftWireMatrix_one] using h

lemma composeCircuit_unitary {a b c : ℕ} (C : Circuit a b) (D : Circuit b c) :
    circuitUnitary (composeCircuit C D) =
      liftWireMatrix (secondCircuitWire C D) (circuitUnitary D) *
        liftWireMatrix (firstCircuitWire C D) (circuitUnitary C) := by
  change ((C.gates.map (mapGate (firstCircuitWire C D))) ++
    (D.gates.map (mapGate (secondCircuitWire C D)))).foldl (fun U g => gateMatrix g * U) 1 = _
  rw [List.foldl_append,foldl_gateMatrix_mul,foldl_mapGate_one,foldl_mapGate_one]
  rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_CircuitLifting
-- END Solutions.CircuitLifting

-- BEGIN Solutions.TraceNormBounds
section p2mFlat_Solutions_TraceNormBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma traceNorm_smul_le {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℂ) (A : Op ι) :
    QAlgorithms.traceNorm (c • A) ≤ ‖c‖ * QAlgorithms.traceNorm A := by
  obtain ⟨W,hW,hA⟩ := matrix_polar_decomposition (c • A)
  have he : Wᴴ * (c • A) = cfc Real.sqrt ((c • A)ᴴ * (c • A)) := by
    have h := congrArg (fun Z => Wᴴ*Z) hA
    simpa only [← Matrix.mul_assoc,hW,Matrix.one_mul] using h
  have hW' : (Wᴴ)ᴴ * Wᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose];exact mul_eq_one_comm.mp hW
  calc
    _ = (Wᴴ * (c • A)).trace.re := by rw [he];rfl
    _ ≤ ‖(Wᴴ * (c • A)).trace‖ := Complex.re_le_norm _
    _ = ‖c‖ * ‖(Wᴴ * A).trace‖ := by rw [Matrix.mul_smul,Matrix.trace_smul,norm_smul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (unitary_trace_bound hW' A) (norm_nonneg _)

lemma traceNorm_smul {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℂ) (A : Op ι) :
    QAlgorithms.traceNorm (c • A) = ‖c‖ * QAlgorithms.traceNorm A := by
  by_cases hc : c = 0
  · subst c;simp [QAlgorithms.traceNorm]
  apply le_antisymm (traceNorm_smul_le c A)
  have h := traceNorm_smul_le c⁻¹ (c • A)
  rw [smul_smul,inv_mul_cancel₀ hc,one_smul,norm_inv] at h
  have h' := mul_le_mul_of_nonneg_left h (norm_nonneg c)
  have hc' : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  simpa only [← mul_assoc,mul_inv_cancel₀ hc',one_mul] using h'

lemma traceNorm_sum_le {ι e : Type} [Fintype ι] [DecidableEq ι]
    (s : Finset e) (A : e → Op ι) :
    QAlgorithms.traceNorm (∑ i ∈ s,A i) ≤ ∑ i ∈ s,QAlgorithms.traceNorm (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [QAlgorithms.traceNorm]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (traceNorm_add_le _ _).trans (add_le_add le_rfl ih)

lemma traceNorm_two_isometries {a b : Type} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (V W : Matrix b a ℂ) (hV : Vᴴ*V=1) (hW : Wᴴ*W=1) (A : Op a) :
    QAlgorithms.traceNorm (V*A*Wᴴ) = QAlgorithms.traceNorm A := by
  have he : (V*A*Wᴴ)ᴴ * (V*A*Wᴴ) = W*(Aᴴ*A)*Wᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V,hV,Matrix.one_mul]
  unfold QAlgorithms.traceNorm
  rw [he,← isometryConjugation_cfc_sqrt W hW _ (Matrix.isHermitian_conjTranspose_mul_self A),
    Matrix.trace_mul_cycle,hW,Matrix.one_mul]

def inclusionMatrix {a b : Type} (e : a ↪ b) : Matrix b a ℂ :=
  fun y x => if y=e x then 1 else 0

lemma inclusionMatrix_isometry {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    (e : a ↪ b) : (inclusionMatrix e)ᴴ * inclusionMatrix e = 1 := by
  ext x y
  simp [inclusionMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,e.injective.eq_iff,eq_comm]

lemma traceNorm_single {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) :
    QAlgorithms.traceNorm (Matrix.single i j (1 : ℂ)) = 1 := by
  let ei : Unit ↪ ι := ⟨fun _ => i,fun x y _ => Subsingleton.elim x y⟩
  let ej : Unit ↪ ι := ⟨fun _ => j,fun x y _ => Subsingleton.elim x y⟩
  have he : Matrix.single i j (1 : ℂ) = inclusionMatrix ei * (1 : Op Unit) * (inclusionMatrix ej)ᴴ := by
    ext x y
    simp [inclusionMatrix,ei,ej,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.single_apply,eq_comm]
    split_ifs <;> simp_all
  rw [he,traceNorm_two_isometries _ _ (inclusionMatrix_isometry ei) (inclusionMatrix_isometry ej)]
  simp [QAlgorithms.traceNorm]

lemma traceNorm_kronecker_single {a r : Type} [Fintype a] [Fintype r] [DecidableEq a]
    [DecidableEq r] (i j : r) (A : Op a) :
    QAlgorithms.traceNorm (Matrix.kronecker (Matrix.single i j (1 : ℂ)) A) = QAlgorithms.traceNorm A := by
  let ei : a ↪ r×a := ⟨fun x => (i,x),fun x y h => congrArg Prod.snd h⟩
  let ej : a ↪ r×a := ⟨fun x => (j,x),fun x y h => congrArg Prod.snd h⟩
  have he : Matrix.kronecker (Matrix.single i j (1 : ℂ)) A =
      inclusionMatrix ei * A * (inclusionMatrix ej)ᴴ := by
    ext x y
    simp [inclusionMatrix,ei,ej,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.single_apply,
      Matrix.kronecker,Matrix.kroneckerMap_apply,eq_comm,Prod.ext_iff,ite_and]
    have hstar (p : Prop) [Decidable p] : starRingEnd ℂ (if p then 1 else 0) =
        if p then 1 else 0 := by split_ifs <;> simp
    by_cases hi : i=x.1 <;> by_cases hj : j=y.1 <;> simp [hi,hj,hstar]
  rw [he,traceNorm_two_isometries _ _ (inclusionMatrix_isometry ei) (inclusionMatrix_isometry ej)]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TraceNormBounds
-- END Solutions.TraceNormBounds

-- BEGIN Solutions.ClassicalGatePrimitives
section p2mFlat_Solutions_ClassicalGatePrimitives

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def basisPermutationUnitary {a : Type} [Fintype a] [DecidableEq a] (e : a ≃ a) :
    Matrix.unitaryGroup a ℂ := by
  let P : Op a := inclusionMatrix e.toEmbedding
  have hP : Pᴴ*P=1 := inclusionMatrix_isometry e.toEmbedding
  exact ⟨P,hP,mul_eq_one_comm.mp hP⟩

lemma basisPermutationUnitary_apply {a : Type} [Fintype a] [DecidableEq a]
    (e : a ≃ a) (x y : a) :
    (basisPermutationUnitary e : Op a) x y = if x=e y then 1 else 0 := by
  simp [basisPermutationUnitary,inclusionMatrix]

def controlledMatrix (U : Op Bool) : Op (Bool×Bool) :=
  fun p q => if p.1=q.1 then if p.1 then U p.2 q.2 else (1 : Op Bool) p.2 q.2 else 0

lemma controlledMatrix_unitary (U : Matrix.unitaryGroup Bool ℂ) :
    (controlledMatrix U)ᴴ * controlledMatrix U = 1 := by
  ext p q
  rcases p with ⟨c,x⟩
  rcases q with ⟨c',y⟩
  have hU := congrArg (fun A : Op Bool => A x y) U.property.1
  change ∑ z, star ((U : Op Bool) z x)*(U : Op Bool) z y = (1 : Op Bool) x y at hU
  cases c <;> cases c' <;> cases x <;> cases y
  <;> simp [controlledMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
    Fintype.sum_bool,Matrix.one_apply] at hU ⊢
  <;> exact hU

def controlledUnitary (U : Matrix.unitaryGroup Bool ℂ) : Matrix.unitaryGroup (Bool×Bool) ℂ :=
  ⟨controlledMatrix U,controlledMatrix_unitary U,mul_eq_one_comm.mp (controlledMatrix_unitary U)⟩

/-- NOT is an allowed one-qubit elementary gate. -/
def notUnitary : Matrix.unitaryGroup Bool ℂ := basisPermutationUnitary Equiv.boolNot

/-- CNOT is an allowed two-qubit elementary gate. -/
def cnotUnitary : Matrix.unitaryGroup (Bool×Bool) ℂ := controlledUnitary notUnitary

/-- SWAP is an allowed two-qubit elementary gate. -/
def swapUnitary : Matrix.unitaryGroup (Bool×Bool) ℂ := basisPermutationUnitary (Equiv.prodComm Bool Bool)

lemma notUnitary_apply (x y : Bool) : (notUnitary : Op Bool) x y = if x=(!y) then 1 else 0 := by
  simp [notUnitary,basisPermutationUnitary_apply,Equiv.boolNot]

lemma cnotUnitary_apply (p q : Bool×Bool) :
    (cnotUnitary : Op (Bool×Bool)) p q = if p=(q.1,Bool.xor q.1 q.2) then 1 else 0 := by
  rcases p with ⟨c,x⟩
  rcases q with ⟨c',y⟩
  cases c <;> cases c' <;> cases x <;> cases y <;>
    simp [cnotUnitary,controlledUnitary,controlledMatrix,notUnitary,Matrix.one_apply,
      basisPermutationUnitary_apply,Equiv.boolNot]

lemma swapUnitary_apply (p q : Bool×Bool) :
    (swapUnitary : Op (Bool×Bool)) p q = if p=(q.2,q.1) then 1 else 0 := by
  simp [swapUnitary,basisPermutationUnitary_apply,Prod.swap]

def sqrtNotMatrix : Op Bool :=
  fun x y => if x=y then (1+Complex.I)/2 else (1-Complex.I)/2

lemma sqrtNotMatrix_unitary : sqrtNotMatrixᴴ*sqrtNotMatrix=1 := by
  ext x y
  cases x <;> cases y <;>
    norm_num [sqrtNotMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_bool,Matrix.one_apply]
  <;> ring_nf <;> norm_num [Complex.I_sq,starRingEnd_apply,star_ofNat]

lemma sqrtNotMatrix_square : sqrtNotMatrix*sqrtNotMatrix=(notUnitary : Op Bool) := by
  ext x y
  cases x <;> cases y <;>
    norm_num [sqrtNotMatrix,Matrix.mul_apply,Fintype.sum_bool,notUnitary_apply]
  <;> ring_nf <;> norm_num [Complex.I_sq,starRingEnd_apply,star_ofNat]

def sqrtNotUnitary : Matrix.unitaryGroup Bool ℂ :=
  ⟨sqrtNotMatrix,sqrtNotMatrix_unitary,mul_eq_one_comm.mp sqrtNotMatrix_unitary⟩


end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ClassicalGatePrimitives
-- END Solutions.ClassicalGatePrimitives

-- BEGIN Solutions.PermutationMatrixAlgebra
section p2mFlat_Solutions_PermutationMatrixAlgebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma basisPermutation_mul {a : Type} [Fintype a] [DecidableEq a] (e : a ≃ a) (A : Op a) :
    (basisPermutationUnitary e : Op a)*A = A.submatrix e.symm id := by
  ext x y
  simp only [Matrix.mul_apply,basisPermutationUnitary_apply,ite_mul,one_mul,zero_mul,
    ← e.symm_apply_eq,Matrix.submatrix_apply,id_eq]
  simp

lemma mul_basisPermutation {a : Type} [Fintype a] [DecidableEq a] (e : a ≃ a) (A : Op a) :
    A*(basisPermutationUnitary e : Op a) = A.submatrix id e := by
  ext x y
  simp [Matrix.mul_apply,basisPermutationUnitary_apply,mul_ite]

lemma basisPermutation_conjTranspose {a : Type} [Fintype a] [DecidableEq a] (e : a ≃ a) :
    (basisPermutationUnitary e : Op a)ᴴ = (basisPermutationUnitary e.symm : Op a) := by
  ext x y
  simp only [Matrix.conjTranspose_apply,basisPermutationUnitary_apply]
  by_cases h : x=e.symm y
  · have hy : y=e x := by rw [h,e.apply_symm_apply]
    simp only [if_pos h,if_pos hy,star_one]
  · have hy : ¬y=e x := by intro hy;apply h;rw [hy,e.symm_apply_apply]
    simp only [if_neg h,if_neg hy,star_zero]

lemma basisPermutation_conjugation {a : Type} [Fintype a] [DecidableEq a] (e : a ≃ a) (A : Op a) :
    (basisPermutationUnitary e : Op a)*A*(basisPermutationUnitary e : Op a)ᴴ =
      Matrix.reindex e e A := by
  rw [basisPermutation_conjTranspose,basisPermutation_mul,mul_basisPermutation]
  rfl

lemma blockDiagonal_basisPermutation {a b : Type} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (e : b ≃ b) (F : b → Op a) :
    (basisPermutationUnitary (Equiv.prodCongr (Equiv.refl a) e) : Op (a×b))*
      Matrix.blockDiagonal F *
      (basisPermutationUnitary (Equiv.prodCongr (Equiv.refl a) e) : Op (a×b))ᴴ =
      Matrix.blockDiagonal (fun c => F (e.symm c)) := by
  rw [basisPermutation_conjugation]
  ext p q
  simp [Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.blockDiagonal_apply]

lemma basisPermutation_mul_basis {a : Type} [Fintype a] [DecidableEq a] (e f : a ≃ a) :
    (basisPermutationUnitary e : Op a)*(basisPermutationUnitary f : Op a) =
      (basisPermutationUnitary (f.trans e) : Op a) := by
  rw [basisPermutation_mul]
  ext x y
  simp only [Matrix.submatrix_apply,id_eq,basisPermutationUnitary_apply,Equiv.trans_apply,e.symm_apply_eq]
  split_ifs <;> rfl

lemma basisPermutation_refl {a : Type} [Fintype a] [DecidableEq a] :
    (basisPermutationUnitary (Equiv.refl a) : Op a)=1 := by
  ext x y
  simp [basisPermutationUnitary_apply,Matrix.one_apply]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_PermutationMatrixAlgebra
-- END Solutions.PermutationMatrixAlgebra

-- BEGIN Solutions.Toffoli
section p2mFlat_Solutions_Toffoli

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def threeWireEquiv : Bits 3 ≃ Bool×(Bool×Bool) where
  toFun x := (x 2,(x 0,x 1))
  invFun p := ![p.2.1,p.2.2,p.1]
  left_inv x := by funext i;fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨t,a,b⟩;rfl

def xorControlEquiv : (Bool×Bool) ≃ (Bool×Bool) where
  toFun p := (p.1,Bool.xor p.1 p.2)
  invFun p := (p.1,Bool.xor p.1 p.2)
  left_inv p := by rcases p with ⟨a,b⟩;cases a <;> cases b <;> rfl
  right_inv p := by rcases p with ⟨a,b⟩;cases a <;> cases b <;> rfl

def xorControls : Op (Bool×(Bool×Bool)) :=
  basisPermutationUnitary (Equiv.prodCongr (Equiv.refl Bool) xorControlEquiv)

lemma xorControls_selfAdjoint : xorControlsᴴ=xorControls := by
  rw [xorControls,basisPermutation_conjTranspose]
  rfl

lemma reindex_controlled_first (U : Matrix.unitaryGroup Bool ℂ) :
    Matrix.reindex threeWireEquiv threeWireEquiv (gateMatrix (.two 0 2 (by decide) (controlledUnitary U))) =
      Matrix.blockDiagonal (fun c : Bool×Bool => if c.1 then (U : Op Bool) else 1) := by
  ext p q
  rcases p with ⟨x,a,b⟩
  rcases q with ⟨y,a',b'⟩
  cases a <;> cases b <;> cases a' <;> cases b'
  <;> simp [Matrix.reindex_apply,Matrix.submatrix_apply,threeWireEquiv,gateMatrix,
    controlledUnitary,controlledMatrix,Matrix.blockDiagonal_apply,Fin.forall_fin_succ,Matrix.one_apply]

lemma reindex_controlled_second (U : Matrix.unitaryGroup Bool ℂ) :
    Matrix.reindex threeWireEquiv threeWireEquiv (gateMatrix (.two 1 2 (by decide) (controlledUnitary U))) =
      Matrix.blockDiagonal (fun c : Bool×Bool => if c.2 then (U : Op Bool) else 1) := by
  ext p q
  rcases p with ⟨x,a,b⟩
  rcases q with ⟨y,a',b'⟩
  cases a <;> cases b <;> cases a' <;> cases b'
  <;> simp [Matrix.reindex_apply,Matrix.submatrix_apply,threeWireEquiv,gateMatrix,
    controlledUnitary,controlledMatrix,Matrix.blockDiagonal_apply,Fin.forall_fin_succ,Matrix.one_apply]

lemma reindex_cnot_controls :
    Matrix.reindex threeWireEquiv threeWireEquiv (gateMatrix (.two 0 1 (by decide) cnotUnitary)) =
      xorControls := by
  ext p q
  rcases p with ⟨x,a,b⟩
  rcases q with ⟨y,a',b'⟩
  cases a <;> cases b <;> cases a' <;> cases b'
  <;> simp [Matrix.reindex_apply,Matrix.submatrix_apply,threeWireEquiv,gateMatrix,cnotUnitary_apply,
    xorControls,basisPermutationUnitary_apply,xorControlEquiv,Fin.forall_fin_succ,Prod.ext_iff,ite_and]

lemma xorControls_block (F : Bool×Bool → Op Bool) :
    xorControls*Matrix.blockDiagonal F*xorControls =
      Matrix.blockDiagonal (fun c => F (xorControlEquiv c)) := by
  have h := blockDiagonal_basisPermutation xorControlEquiv F
  change xorControls*Matrix.blockDiagonal F*xorControlsᴴ = _ at h
  rw [xorControls_selfAdjoint] at h
  exact h

/-- The standard five-two-qubit-gate Toffoli construction. -/
def toffoliCircuit : Circuit 3 3 where
  wires := 3
  input_fits := le_rfl
  output := Function.Embedding.refl _
  gates := [
    .two 1 2 (by decide) (controlledUnitary sqrtNotUnitary),
    .two 0 1 (by decide) cnotUnitary,
    .two 1 2 (by decide) (controlledUnitary (star sqrtNotUnitary)),
    .two 0 1 (by decide) cnotUnitary,
    .two 0 2 (by decide) (controlledUnitary sqrtNotUnitary)]

lemma toffoliCircuit_size : circuitSize toffoliCircuit=8 := rfl

lemma toffoliCircuit_blocks :
    Matrix.reindex threeWireEquiv threeWireEquiv (circuitUnitary toffoliCircuit) =
      Matrix.blockDiagonal (fun c : Bool×Bool => if c.1 && c.2 then (notUnitary : Op Bool) else 1) := by
  let F₁ : Bool×Bool → Op Bool := fun c => if c.1 then (sqrtNotUnitary : Op Bool) else 1
  let F₂ : Bool×Bool → Op Bool := fun c => if c.2 then (sqrtNotUnitary : Op Bool) else 1
  let F₂' : Bool×Bool → Op Bool := fun c => if c.2 then (star sqrtNotUnitary : Matrix.unitaryGroup Bool ℂ) else 1
  have hreg : Matrix.reindex threeWireEquiv threeWireEquiv (circuitUnitary toffoliCircuit) =
      Matrix.blockDiagonal F₁ * xorControls * Matrix.blockDiagonal F₂' * xorControls * Matrix.blockDiagonal F₂ := by
    dsimp only [circuitUnitary,toffoliCircuit]
    change Matrix.reindex threeWireEquiv threeWireEquiv
      (gateMatrix (w:=3) (.two 0 2 (by decide) (controlledUnitary sqrtNotUnitary)) *
        (gateMatrix (w:=3) (.two 0 1 (by decide) cnotUnitary) *
          (gateMatrix (w:=3) (.two 1 2 (by decide) (controlledUnitary (star sqrtNotUnitary))) *
            (gateMatrix (w:=3) (.two 0 1 (by decide) cnotUnitary) *
              (gateMatrix (w:=3) (.two 1 2 (by decide) (controlledUnitary sqrtNotUnitary)) *
                (1 : Op (Bits 3))))))) = _
    have hm (A B : Op (Bits 3)) : Matrix.reindex threeWireEquiv threeWireEquiv (A*B) =
        Matrix.reindex threeWireEquiv threeWireEquiv A * Matrix.reindex threeWireEquiv threeWireEquiv B :=
      (reindex_mul threeWireEquiv threeWireEquiv threeWireEquiv A B).symm
    simp only [Matrix.mul_one,hm,reindex_controlled_first,reindex_controlled_second,reindex_cnot_controls]
    simp only [F₁,F₂,F₂',Matrix.mul_assoc]

  rw [hreg]
  calc
    _ = Matrix.blockDiagonal F₁ * (xorControls * Matrix.blockDiagonal F₂' * xorControls) *
        Matrix.blockDiagonal F₂ := by simp only [Matrix.mul_assoc]
    _ = Matrix.blockDiagonal F₁ * Matrix.blockDiagonal (fun c => F₂' (xorControlEquiv c)) *
        Matrix.blockDiagonal F₂ := by rw [xorControls_block]
    _ = Matrix.blockDiagonal (fun c => F₁ c * F₂' (xorControlEquiv c) * F₂ c) := by
      rw [← Matrix.blockDiagonal_mul,← Matrix.blockDiagonal_mul]
    _ = _ := by
      congr 1
      funext c
      rcases c with ⟨a,b⟩
      have hco := mul_eq_one_comm.mp sqrtNotMatrix_unitary
      cases a <;> cases b
      <;> simp [F₁,F₂,F₂',xorControlEquiv,sqrtNotUnitary,Unitary.coe_star,
        Matrix.star_eq_conjTranspose,sqrtNotMatrix_unitary,hco,sqrtNotMatrix_square]

def toffoliTargetEquiv : (Bool×(Bool×Bool)) ≃ (Bool×(Bool×Bool)) where
  toFun p := (Bool.xor (p.2.1 && p.2.2) p.1,p.2)
  invFun p := (Bool.xor (p.2.1 && p.2.2) p.1,p.2)
  left_inv p := by rcases p with ⟨t,a,b⟩;cases t <;> cases a <;> cases b <;> rfl
  right_inv p := by rcases p with ⟨t,a,b⟩;cases t <;> cases a <;> cases b <;> rfl

def toffoliBitsEquiv : Bits 3 ≃ Bits 3 :=
  (threeWireEquiv.trans toffoliTargetEquiv).trans threeWireEquiv.symm

lemma toffoliPermutation_blocks :
    Matrix.reindex threeWireEquiv threeWireEquiv (basisPermutationUnitary toffoliBitsEquiv : Op (Bits 3)) =
      Matrix.blockDiagonal (fun c : Bool×Bool => if c.1 && c.2 then (notUnitary : Op Bool) else 1) := by
  ext p q
  rcases p with ⟨x,a,b⟩
  rcases q with ⟨y,a',b'⟩
  cases a <;> cases b <;> cases a' <;> cases b' <;> cases x <;> cases y
  <;> simp [Matrix.reindex_apply,Matrix.submatrix_apply,basisPermutationUnitary_apply,
    toffoliBitsEquiv,threeWireEquiv,toffoliTargetEquiv,Matrix.blockDiagonal_apply,
    notUnitary_apply,Matrix.one_apply]

lemma toffoliCircuit_unitary : circuitUnitary toffoliCircuit =
    (basisPermutationUnitary toffoliBitsEquiv : Op (Bits 3)) := by
  apply (reindexStarAlgEquiv threeWireEquiv).injective
  change Matrix.reindex threeWireEquiv threeWireEquiv (circuitUnitary toffoliCircuit) =
    Matrix.reindex threeWireEquiv threeWireEquiv (basisPermutationUnitary toffoliBitsEquiv : Op (Bits 3))
  rw [toffoliCircuit_blocks,toffoliPermutation_blocks]

lemma toffoliBitsEquiv_apply (x : Bits 3) :
    toffoliBitsEquiv x = ![x 0,x 1,Bool.xor (x 0 && x 1) (x 2)] := rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_Toffoli
-- END Solutions.Toffoli

-- BEGIN Solutions.ClassicalWireLifting
section p2mFlat_Solutions_ClassicalWireLifting

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def liftWireEquiv {w v : ℕ} (e : Fin w ↪ Fin v) (p : Bits w ≃ Bits w) : Bits v ≃ Bits v :=
  ((splitSelected e).trans (Equiv.prodCongr p (Equiv.refl (Unselected e → Bool)))).trans (splitSelected e).symm

lemma splitSelected_liftWireEquiv {w v : ℕ} (e : Fin w ↪ Fin v) (p : Bits w ≃ Bits w) (x : Bits v) :
    splitSelected e (liftWireEquiv e p x) = (p ((splitSelected e x).1),(splitSelected e x).2) := by
  simp only [liftWireEquiv,Equiv.trans_apply,Equiv.prodCongr_apply,Equiv.refl_apply,Equiv.apply_symm_apply]
  rfl

lemma liftWireEquiv_selected {w v : ℕ} (e : Fin w ↪ Fin v) (p : Bits w ≃ Bits w)
    (x : Bits v) (i : Fin w) : liftWireEquiv e p x (e i) = p (fun j => x (e j)) i := by
  exact congrFun (congrArg Prod.fst (splitSelected_liftWireEquiv e p x)) i

lemma liftWireEquiv_unselected {w v : ℕ} (e : Fin w ↪ Fin v) (p : Bits w ≃ Bits w)
    (x : Bits v) (i : Unselected e) : liftWireEquiv e p x i.val=x i.val := by
  exact congrFun (congrArg Prod.snd (splitSelected_liftWireEquiv e p x)) i

lemma liftWireMatrix_permutation {w v : ℕ} (e : Fin w ↪ Fin v) (p : Bits w ≃ Bits w) :
    liftWireMatrix e (basisPermutationUnitary p : Op (Bits w)) =
      (basisPermutationUnitary (liftWireEquiv e p) : Op (Bits v)) := by
  ext x y
  rw [liftWireMatrix_apply,basisPermutationUnitary_apply,basisPermutationUnitary_apply]
  have he : x=liftWireEquiv e p y ↔
      (fun i => x (e i))=p (fun i => y (e i)) ∧
      (fun i : Unselected e => x i.val)=(fun i : Unselected e => y i.val) := by
    rw [← (splitSelected e).injective.eq_iff,splitSelected_liftWireEquiv,Prod.ext_iff]
    rfl
  simp only [he]
  split_ifs <;> simp_all

lemma liftedToffoli_unitary {w : ℕ} (e : Fin 3 ↪ Fin w) :
    (toffoliCircuit.gates.map (mapGate e)).foldl (fun U g => gateMatrix g*U) 1 =
      (basisPermutationUnitary (liftWireEquiv e toffoliBitsEquiv) : Op (Bits w)) := by
  rw [foldl_mapGate_one]
  change liftWireMatrix e (circuitUnitary toffoliCircuit) = _
  rw [toffoliCircuit_unitary,liftWireMatrix_permutation]

lemma liftedToffoli_gates_length {w : ℕ} (e : Fin 3 ↪ Fin w) :
    (toffoliCircuit.gates.map (mapGate e)).length=5 := by rw [List.length_map];rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ClassicalWireLifting
-- END Solutions.ClassicalWireLifting

-- BEGIN Solutions.ClosedCircuits
section p2mFlat_Solutions_ClosedCircuits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev gateListCircuit {w : ℕ} (gs : List (Gate w)) : Circuit w w where
  wires := w
  input_fits := le_rfl
  output := Function.Embedding.refl _
  gates := gs

lemma gateListCircuit_input {w : ℕ} (gs : List (Gate w)) :
    inputEmbedding (gateListCircuit gs)=(1 : Op (Bits w)) := by
  ext x y
  change (if (∀ i : Fin w,x i=y i) ∧ (∀ i : Fin w,w ≤ i.val → x i=false) then (1:ℂ) else 0) =
    (1 : Op (Bits w)) x y
  have hn (i : Fin w) : ¬ (w ≤ i.val) := Nat.not_le.mpr i.isLt
  simp [hn,Matrix.one_apply,← funext_iff]

lemma gateListCircuit_discard {w : ℕ} (gs : List (Gate w)) (Y : Op (Bits w)) :
    discard (gateListCircuit gs) Y=Y := by
  ext z z'
  change (∑ x : Bits w, ∑ y : Bits w,
    if (∀ i,x i=z i) ∧ (∀ i,y i=z' i) ∧ (∀ t,(∀ i : Fin w,i≠t) → x t=y t) then Y x y else 0)=Y z z'
  have hn (t : Fin w) : ¬∀ i : Fin w,i≠t := fun h => h t rfl
  simp [hn,← funext_iff,ite_and]

lemma gateListCircuit_channel {w : ℕ} (gs : List (Gate w)) (X : Op (Bits w)) :
    circuitChannel (gateListCircuit gs) X=
      (circuitUnitary (gateListCircuit gs) : Op (Bits w))*X*(circuitUnitary (gateListCircuit gs) : Op (Bits w))ᴴ := by
  unfold circuitChannel
  rw [gateListCircuit_input,Matrix.mul_one,gateListCircuit_discard]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ClosedCircuits
-- END Solutions.ClosedCircuits

-- BEGIN Solutions.ReversibleBoolean
section p2mFlat_Solutions_ReversibleBoolean

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma bool_xor_cancel_left (a b : Bool) : Bool.xor a (Bool.xor a b)=b := by
  cases a <;> cases b <;> rfl

def notWireEquiv {w : ℕ} (t : Fin w) : Bits w ≃ Bits w where
  toFun x := Function.update x t (!x t)
  invFun x := Function.update x t (!x t)
  left_inv x := by funext i;by_cases hi : i=t <;> simp [Function.update,hi]
  right_inv x := by funext i;by_cases hi : i=t <;> simp [Function.update,hi]

def xorWireEquiv {w : ℕ} (a t : Fin w) (hat : a ≠ t) : Bits w ≃ Bits w where
  toFun x := Function.update x t (Bool.xor (x a) (x t))
  invFun x := Function.update x t (Bool.xor (x a) (x t))
  left_inv x := by
    funext i
    by_cases hi : i=t
    · subst i;simp [Function.update,hat,bool_xor_cancel_left]
    · simp [Function.update,hi]
  right_inv x := by
    funext i
    by_cases hi : i=t
    · subst i;simp [Function.update,hat,bool_xor_cancel_left]
    · simp [Function.update,hi]

def andXorWireEquiv {w : ℕ} (a b t : Fin w) (hat : a ≠ t) (hbt : b ≠ t) : Bits w ≃ Bits w where
  toFun x := Function.update x t (Bool.xor (x a && x b) (x t))
  invFun x := Function.update x t (Bool.xor (x a && x b) (x t))
  left_inv x := by
    funext i
    by_cases hi : i=t
    · subst i;simp [Function.update,hat,hbt,bool_xor_cancel_left]
    · simp [Function.update,hi]
  right_inv x := by
    funext i
    by_cases hi : i=t
    · subst i;simp [Function.update,hat,hbt,bool_xor_cancel_left]
    · simp [Function.update,hi]

lemma gateMatrix_not {w : ℕ} (t : Fin w) :
    gateMatrix (.one t notUnitary)=(basisPermutationUnitary (notWireEquiv t) : Op (Bits w)) := by
  ext x y
  have he : x=notWireEquiv t y ↔ (∀ s,s≠t → x s=y s) ∧ x t=(!y t) := by
    constructor
    · rintro rfl
      constructor
      · intro s hs;simp [notWireEquiv,Function.update,hs]
      · simp [notWireEquiv,Function.update]
    · rintro ⟨hrest,ht⟩
      funext s
      by_cases hs : s=t
      · subst s;simpa [notWireEquiv,Function.update] using ht
      · simpa [notWireEquiv,Function.update,hs] using hrest s hs
  simp only [gateMatrix,notUnitary_apply,basisPermutationUnitary_apply,he,ite_and]

lemma gateMatrix_cnot {w : ℕ} (a t : Fin w) (hat : a≠t) :
    gateMatrix (.two a t hat cnotUnitary)=
      (basisPermutationUnitary (xorWireEquiv a t hat) : Op (Bits w)) := by
  ext x y
  have he : x=xorWireEquiv a t hat y ↔
      (∀ s,s≠a → s≠t → x s=y s) ∧ (x a=y a ∧ x t=Bool.xor (y a) (y t)) := by
    constructor
    · rintro rfl
      constructor
      · intro s hsa hst;simp [xorWireEquiv,Function.update,hst]
      · constructor <;> simp [xorWireEquiv,Function.update,hat]
    · rintro ⟨hrest,ha,ht⟩
      funext s
      by_cases hs : s=t
      · subst s;simpa [xorWireEquiv,Function.update] using ht
      · by_cases hsa : s=a
        · subst s;simpa [xorWireEquiv,Function.update,hat] using ha
        · simpa [xorWireEquiv,Function.update,hs] using hrest s hsa hs
  simp only [gateMatrix,cnotUnitary_apply,basisPermutationUnitary_apply,he,Prod.mk.injEq,ite_and]

def threeWireEmbedding {w : ℕ} (a b t : Fin w) (hab : a≠b) (hat : a≠t) (hbt : b≠t) : Fin 3 ↪ Fin w where
  toFun := ![a,b,t]
  inj' i j h := by fin_cases i <;> fin_cases j <;> simp_all

lemma liftedToffoli_equiv {w : ℕ} (a b t : Fin w) (hab : a≠b) (hat : a≠t) (hbt : b≠t) :
    liftWireEquiv (threeWireEmbedding a b t hab hat hbt) toffoliBitsEquiv =
      andXorWireEquiv a b t hat hbt := by
  let e := threeWireEmbedding a b t hab hat hbt
  apply Equiv.ext
  intro x
  have ha : liftWireEquiv e toffoliBitsEquiv x a=x a := by
    have h := liftWireEquiv_selected e toffoliBitsEquiv x (0:Fin 3)
    simpa [e,threeWireEmbedding,toffoliBitsEquiv_apply] using h
  have hb : liftWireEquiv e toffoliBitsEquiv x b=x b := by
    have h := liftWireEquiv_selected e toffoliBitsEquiv x (1:Fin 3)
    simpa [e,threeWireEmbedding,toffoliBitsEquiv_apply] using h
  have ht : liftWireEquiv e toffoliBitsEquiv x t=Bool.xor (x a && x b) (x t) := by
    have h := liftWireEquiv_selected e toffoliBitsEquiv x (2:Fin 3)
    simpa [e,threeWireEmbedding,toffoliBitsEquiv_apply] using h
  funext i
  by_cases hit : i=t
  · subst i;simpa [andXorWireEquiv,Function.update] using ht
  · by_cases hia : i=a
    · subst i;simpa [andXorWireEquiv,Function.update,hat] using ha
    · by_cases hib : i=b
      · subst i;simpa [andXorWireEquiv,Function.update,hbt] using hb
      · have hn : ∀ j : Fin 3,e j≠i := by
          intro j
          fin_cases j
          · simpa [e,threeWireEmbedding] using Ne.symm hia
          · simpa [e,threeWireEmbedding] using Ne.symm hib
          · simpa [e,threeWireEmbedding] using Ne.symm hit
        have h := liftWireEquiv_unselected e toffoliBitsEquiv x ⟨i,hn⟩
        simpa [andXorWireEquiv,Function.update,hit] using h

def andXorGateList {w : ℕ} (a b t : Fin w) (hat : a≠t) (hbt : b≠t) : List (Gate w) :=
  if hab : a=b then [.two a t hat cnotUnitary]
  else toffoliCircuit.gates.map (mapGate (threeWireEmbedding a b t hab hat hbt))

lemma andXorGateList_length {w : ℕ} (a b t : Fin w) (hat : a≠t) (hbt : b≠t) :
    (andXorGateList a b t hat hbt).length ≤ 5 := by
  unfold andXorGateList
  split_ifs
  · simp
  · rw [liftedToffoli_gates_length]

lemma andXorGateList_unitary {w : ℕ} (a b t : Fin w) (hat : a≠t) (hbt : b≠t) :
    (andXorGateList a b t hat hbt).foldl (fun U g => gateMatrix g*U) 1 =
      (basisPermutationUnitary (andXorWireEquiv a b t hat hbt) : Op (Bits w)) := by
  unfold andXorGateList
  split_ifs with hab
  · subst b
    simp only [List.foldl_cons,List.foldl_nil,Matrix.mul_one,gateMatrix_cnot]
    have he : xorWireEquiv a t hat=andXorWireEquiv a a t hat hbt := by
      apply Equiv.ext
      intro x
      simp [xorWireEquiv,andXorWireEquiv]
    rw [he]
  · rw [liftedToffoli_unitary,liftedToffoli_equiv]

inductive ReversibleOp (w : ℕ) where
  | bitNot (t : Fin w)
  | bitXor (a t : Fin w) (distinct : a≠t)
  | bitAndXor (a b t : Fin w) (first_distinct : a≠t) (second_distinct : b≠t)

def reversibleOpEquiv {w : ℕ} : ReversibleOp w → Bits w ≃ Bits w
  | .bitNot t => notWireEquiv t
  | .bitXor a t h => xorWireEquiv a t h
  | .bitAndXor a b t ha hb => andXorWireEquiv a b t ha hb

def compileReversibleOp {w : ℕ} : ReversibleOp w → List (Gate w)
  | .bitNot t => [.one t notUnitary]
  | .bitXor a t h => [.two a t h cnotUnitary]
  | .bitAndXor a b t ha hb => andXorGateList a b t ha hb

lemma compileReversibleOp_length {w : ℕ} (op : ReversibleOp w) :
    (compileReversibleOp op).length ≤ 5 := by
  cases op with
  | bitNot t => simp [compileReversibleOp]
  | bitXor a t h => simp [compileReversibleOp]
  | bitAndXor a b t ha hb => exact andXorGateList_length a b t ha hb

lemma compileReversibleOp_unitary {w : ℕ} (op : ReversibleOp w) :
    (compileReversibleOp op).foldl (fun U g => gateMatrix g*U) 1 =
      (basisPermutationUnitary (reversibleOpEquiv op) : Op (Bits w)) := by
  cases op with
  | bitNot t => simp [compileReversibleOp,reversibleOpEquiv,gateMatrix_not]
  | bitXor a t h => simp [compileReversibleOp,reversibleOpEquiv,gateMatrix_cnot]
  | bitAndXor a b t ha hb => exact andXorGateList_unitary a b t ha hb

lemma compileReversibleProgram_fold {w : ℕ} (ops : List (ReversibleOp w)) (p : Bits w ≃ Bits w) :
    (ops.flatMap compileReversibleOp).foldl (fun U g => gateMatrix g*U) (basisPermutationUnitary p : Op (Bits w)) =
      (basisPermutationUnitary (ops.foldl (fun p op => p.trans (reversibleOpEquiv op)) p) : Op (Bits w)) := by
  induction ops generalizing p with
  | nil => rfl
  | cons op ops ih =>
    rw [List.flatMap_cons,List.foldl_append,List.foldl_cons]
    rw [foldl_gateMatrix_mul (compileReversibleOp op) (basisPermutationUnitary p : Op (Bits w)),
      compileReversibleOp_unitary,basisPermutation_mul_basis]
    exact ih _

lemma compileReversibleProgram_unitary {w : ℕ} (ops : List (ReversibleOp w)) :
    (ops.flatMap compileReversibleOp).foldl (fun U g => gateMatrix g*U) 1 =
      (basisPermutationUnitary (ops.foldl (fun p op => p.trans (reversibleOpEquiv op)) (Equiv.refl _)) : Op (Bits w)) := by
  have h := compileReversibleProgram_fold ops (Equiv.refl _)
  simpa only [basisPermutation_refl] using h

lemma compileReversibleProgram_length {w : ℕ} (ops : List (ReversibleOp w)) :
    (ops.flatMap compileReversibleOp).length ≤ 5*ops.length := by
  induction ops with
  | nil => simp
  | cons op ops ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    have h := compileReversibleOp_length op
    omega

abbrev reversibleProgramCircuit {w : ℕ} (ops : List (ReversibleOp w)) : Circuit w w where
  wires := w
  input_fits := le_rfl
  output := Function.Embedding.refl _
  gates := ops.flatMap compileReversibleOp

lemma reversibleProgramCircuit_size {w : ℕ} (ops : List (ReversibleOp w)) :
    circuitSize (reversibleProgramCircuit ops) ≤ w+5*ops.length := by
  exact Nat.add_le_add_left (compileReversibleProgram_length ops) w

lemma reversibleProgramCircuit_unitary {w : ℕ} (ops : List (ReversibleOp w)) :
    circuitUnitary (reversibleProgramCircuit ops) =
      (basisPermutationUnitary (ops.foldl (fun p op => p.trans (reversibleOpEquiv op)) (Equiv.refl _)) : Op (Bits w)) := by
  exact compileReversibleProgram_unitary ops

lemma reversibleProgramCircuit_channel {w : ℕ} (ops : List (ReversibleOp w)) (X : Op (Bits w)) :
    circuitChannel (reversibleProgramCircuit ops) X =
      Matrix.reindex (ops.foldl (fun p op => p.trans (reversibleOpEquiv op)) (Equiv.refl _))
        (ops.foldl (fun p op => p.trans (reversibleOpEquiv op)) (Equiv.refl _)) X := by
  have hC : reversibleProgramCircuit ops=gateListCircuit (ops.flatMap compileReversibleOp) := rfl
  rw [hC,gateListCircuit_channel]
  have hU : circuitUnitary (gateListCircuit (ops.flatMap compileReversibleOp)) =
      (basisPermutationUnitary (ops.foldl (fun p op => p.trans (reversibleOpEquiv op)) (Equiv.refl _)) : Op (Bits w)) :=
    compileReversibleProgram_unitary ops
  rw [hU,basisPermutation_conjugation]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ReversibleBoolean
-- END Solutions.ReversibleBoolean

-- BEGIN Solutions.BooleanPrograms
section p2mFlat_Solutions_BooleanPrograms

/- Adapted from the accepted proof of QAlgorithms.gf2_nullvector_circuit,
submission 63bb1527-8a3c-4873-a725-6590f479b916. -/
set_option autoImplicit false
noncomputable section
open QAlgorithms Classical
open scoped BigOperators
namespace RandomDimReduction.Channel.BooleanPrograms
@[simp] lemma bool_false : false = (0 : Bool) := rfl
@[simp] lemma bool_true : true = (1 : Bool) := rfl
@[simp] lemma bool_double (b : Bool) : b + b = 0 := BooleanRing.add_self b

inductive Program : Type → Type → Type 1
  | wire {ι κ : Type} (f : κ → ι) : Program ι κ
  | gate {ι : Type} (op : BoolOp) (a b : ι) : Program ι Unit
  | pair {ι κ τ : Type} : Program ι κ → Program ι τ → Program ι (Sum κ τ)
  | comp {ι κ τ : Type} : Program ι κ → Program κ τ → Program ι τ

def opValue (op : BoolOp) (a b : Bool) : Bool :=
  match op with | .and => a && b | .or => a || b | .not => !a

def Program.value {ι κ : Type} : Program ι κ → (ι → Bool) → κ → Bool
  | .wire f, x => x ∘ f
  | .gate op a b, x => fun _ => opValue op (x a) (x b)
  | .pair p q, x => Sum.elim (p.value x) (q.value x)
  | .comp p q, x => q.value (p.value x)

def Program.cost {ι κ : Type} : Program ι κ → ℕ
  | .wire _ => 0
  | .gate _ _ _ => 1
  | .pair p q => p.cost + q.cost
  | .comp p q => p.cost + q.cost

def values (xs : List Bool) (gs : List BoolGate) : List Bool :=
  gs.foldl (fun vs g => vs ++ [g.value vs]) xs

lemma values_length (xs : List Bool) (gs : List BoolGate) :
    (values xs gs).length = xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp [values]
  | cons g gs ih => simpa [values, List.foldl_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (xs ++ [g.value xs])

lemma values_prefix (xs : List Bool) (gs : List BoolGate) {i : ℕ} (hi : i < xs.length) :
    (values xs gs).getD i false = xs.getD i false := by
  induction gs generalizing xs with
  | nil => rfl
  | cons g gs ih =>
    change (values (xs ++ [g.value xs]) gs).getD i false = _
    rw [ih (xs ++ [g.value xs]) (by simp only [List.length_append, List.length_singleton]; omega)]
    exact List.getD_append xs _ false i hi

def Program.compile {ι κ : Type} : Program ι κ → ℕ → (ι → ℕ) → List BoolGate × (κ → ℕ)
  | .wire f, _, env => ([], env ∘ f)
  | .gate op a b, N, env => ([⟨op, env a, env b⟩], fun _ => N)
  | .pair p q, N, env =>
    let gs := (p.compile N env).1
    let out := (p.compile N env).2
    let hs := (q.compile (N + gs.length) env).1
    let out' := (q.compile (N + gs.length) env).2
    (gs ++ hs, Sum.elim out out')
  | .comp p q, N, env =>
    let gs := (p.compile N env).1
    let out := (p.compile N env).2
    let hs := (q.compile (N + gs.length) out).1
    let out' := (q.compile (N + gs.length) out).2
    (gs ++ hs, out')

def Good (N : ℕ) (gs : List BoolGate) : Prop :=
  ∀ k : Fin gs.length, (gs.get k).a < N + k ∧
    ((gs.get k).op = BoolOp.not ∨ (gs.get k).b < N + k)

lemma good_append {N : ℕ} {gs hs : List BoolGate}
    (hg : Good N gs) (hh : Good (N + gs.length) hs) : Good N (gs ++ hs) := by
  intro k
  by_cases h : k.val < gs.length
  · simpa [List.get_eq_getElem, List.getElem_append_left h] using hg ⟨k, h⟩
  · have hk : k.val - gs.length < hs.length := by simpa using (show k.val - gs.length < hs.length by have := k.isLt; simp only [List.length_append] at this; omega)
    simpa [List.get_eq_getElem, List.getElem_append_right (Nat.le_of_not_gt h),
      show N + gs.length + (k.val - gs.length) = N + k.val by omega] using hh ⟨k.val - gs.length, hk⟩

lemma compile_spec {ι κ : Type} (p : Program ι κ) (N : ℕ) (env : ι → ℕ)
    (he : ∀ i, env i < N) :
    let z := p.compile N env
    z.1.length = p.cost ∧ Good N z.1 ∧ (∀ i, z.2 i < N + z.1.length) ∧
    ∀ xs : List Bool, xs.length = N → ∀ i,
      (values xs z.1).getD (z.2 i) false = p.value (fun j => xs.getD (env j) false) i := by
  induction p generalizing N with
  | wire f => simp [Program.compile, Program.cost, Good, values, Program.value, he]
  | gate op a b =>
    refine ⟨rfl, ?_, ?_, ?_⟩
    · change Good N [⟨op, env a, env b⟩]
      intro k
      have hk : k.val = 0 := by have h := k.isLt; change k.val < 1 at h; omega
      simpa [List.get_eq_getElem, hk] using And.intro (he a) (Or.inr (he b) : op = BoolOp.not ∨ env b < N)
    · intro i; simp [Program.compile]
    · intro xs hx i
      simp [Program.compile, values, Program.value, BoolGate.value, opValue, hx,
        List.getD_eq_getElem?_getD]
      cases op <;> simp
  | @pair ι κ τ p q ihp ihq =>
    obtain ⟨hp, hgp, hop, hvp⟩ := ihp N env he
    obtain ⟨hq, hgq, hoq, hvq⟩ := ihq (N + (p.compile N env).1.length) env (fun i => by have := he i; omega)
    refine ⟨by simp only [Program.compile, Program.cost, List.length_append]; rw [hq, hp], good_append hgp hgq, ?_, ?_⟩
    · intro i; cases i with
      | inl i => simpa [Program.compile, Nat.add_assoc] using (Nat.lt_add_right (q.compile (N + (p.compile N env).1.length) env).1.length (hop i))
      | inr i => simpa [Program.compile, Nat.add_assoc] using hoq i
    · intro xs hx i
      cases i with
      | inl i =>
        change (values xs ((p.compile N env).1 ++ (q.compile (N + (p.compile N env).1.length) env).1)).getD _ false = _
        simp only [values, List.foldl_append]
        change (values (values xs (p.compile N env).1) _).getD _ false = _
        rw [values_prefix _ _ (by rw [values_length, hx]; exact hop i)]
        exact hvp xs hx i
      | inr i =>
        change (values xs ((p.compile N env).1 ++ (q.compile (N + (p.compile N env).1.length) env).1)).getD _ false = _
        simp only [values, List.foldl_append]
        change (values (values xs (p.compile N env).1) _).getD _ false = _
        simp only [Program.compile, Program.value, Sum.elim_inr]
        rw [hvq _ (by rw [values_length, hx])]
        congr 1
        funext j; exact values_prefix xs _ (hx ▸ he j)
  | @comp ι κ τ p q ihp ihq =>
    obtain ⟨hp, hgp, hop, hvp⟩ := ihp N env he
    obtain ⟨hq, hgq, hoq, hvq⟩ := ihq (N + (p.compile N env).1.length) (p.compile N env).2 hop
    refine ⟨by simp only [Program.compile, Program.cost, List.length_append]; rw [hq, hp], good_append hgp hgq,
      by simpa [Program.compile, Nat.add_assoc] using hoq, ?_⟩
    intro xs hx i
    change (values xs ((p.compile N env).1 ++ (q.compile (N + (p.compile N env).1.length) (p.compile N env).2).1)).getD _ false = _
    simp only [values, List.foldl_append]
    change (values (values xs (p.compile N env).1) _).getD _ false = _
    simp only [Program.compile, Program.value]
    rw [hvq _ (by rw [values_length, hx])]
    congr 1
    funext j; exact hvp xs hx j

def HasProgram {ι κ : Type} (f : (ι → Bool) → κ → Bool) (s : ℕ) : Prop :=
  ∃ p : Program ι κ, p.value = f ∧ p.cost ≤ s

lemma hp_wire {ι κ : Type} (f : κ → ι) : HasProgram (fun x => x ∘ f) 0 :=
  ⟨.wire f, rfl, le_rfl⟩

lemma hp_comp {ι κ τ : Type} {f : (ι → Bool) → κ → Bool} {g : (κ → Bool) → τ → Bool}
    {a b : ℕ} (hf : HasProgram f a) (hg : HasProgram g b) : HasProgram (fun x => g (f x)) (a+b) := by
  obtain ⟨p, rfl, hp⟩ := hf; obtain ⟨q, rfl, hq⟩ := hg
  exact ⟨.comp p q, rfl, Nat.add_le_add hp hq⟩

lemma hp_pair {ι κ τ : Type} {f : (ι → Bool) → κ → Bool} {g : (ι → Bool) → τ → Bool}
    {a b : ℕ} (hf : HasProgram f a) (hg : HasProgram g b) :
    HasProgram (fun x => Sum.elim (f x) (g x)) (a+b) := by
  obtain ⟨p, rfl, hp⟩ := hf; obtain ⟨q, rfl, hq⟩ := hg
  exact ⟨.pair p q, rfl, Nat.add_le_add hp hq⟩

lemma hp_mono {ι κ : Type} {f : (ι → Bool) → κ → Bool} {a b : ℕ}
    (hf : HasProgram f a) (h : a ≤ b) : HasProgram f b := by
  obtain ⟨p, hp, hc⟩ := hf; exact ⟨p, hp, hc.trans h⟩

lemma hp_map {ι κ τ : Type} {f : (ι → Bool) → κ → Bool} {a : ℕ}
    (hf : HasProgram f a) (g : τ → κ) : HasProgram (fun x => f x ∘ g) a := by
  simpa using hp_comp hf (hp_wire g)

lemma hp_op {ι : Type} (op : BoolOp) (a b : ι) :
    HasProgram (fun x (_ : Unit) => opValue op (x a) (x b)) 1 :=
  ⟨.gate op a b, rfl, le_rfl⟩

lemma hp_scalar_op {ι : Type} {f g : (ι → Bool) → Unit → Bool} {a b : ℕ}
    (hf : HasProgram f a) (hg : HasProgram g b) (op : BoolOp) :
    HasProgram (fun x (_ : Unit) => opValue op (f x ()) (g x ())) (a+b+1) := by
  exact hp_comp (hp_pair hf hg) (hp_op op (Sum.inl ()) (Sum.inr ()))

lemma hp_neg {ι : Type} {f : (ι → Bool) → Unit → Bool} {a : ℕ}
    (hf : HasProgram f a) : HasProgram (fun x (_ : Unit) => !(f x ())) (a+1) := by
  exact hp_comp hf (hp_op .not () ())

lemma hp_mul {ι : Type} {f g : (ι → Bool) → Unit → Bool} {a b : ℕ}
    (hf : HasProgram f a) (hg : HasProgram g b) :
    HasProgram (fun x (_ : Unit) => f x () * g x ()) (a+b+1) :=
  hp_scalar_op hf hg .and

lemma hp_xor_wires {ι : Type} (a b : ι) :
    HasProgram (fun x (_ : Unit) => x a + x b) 4 := by
  have ho := hp_op (ι := ι) .or a b
  have ha := hp_op (ι := ι) .and a b
  have h := hp_mul ho (hp_neg ha)
  convert h using 1
  funext x u; cases x a <;> cases x b <;> rfl

lemma hp_add {ι : Type} {f g : (ι → Bool) → Unit → Bool} {a b : ℕ}
    (hf : HasProgram f a) (hg : HasProgram g b) :
    HasProgram (fun x (_ : Unit) => f x () + g x ()) (a+b+4) :=
  hp_comp (hp_pair hf hg) (hp_xor_wires (Sum.inl ()) (Sum.inr ()))

lemma hp_const {ι : Type} (i : ι) (b : Bool) :
    HasProgram (fun _ : ι → Bool => fun _ : Unit => b) 3 := by
  have hx := hp_wire (fun _ : Unit => i)
  have hn := hp_neg hx
  cases b with
  | false =>
    have h := hp_mono (hp_mul hx hn) (by decide : 0+(0+1)+1 ≤ 3)
    convert h using 1
    funext x u; dsimp [opValue]; cases x i <;> rfl
  | true =>
    have h := hp_mono (hp_scalar_op hx hn .or) (by decide : 0+(0+1)+1 ≤ 3)
    convert h using 1
    funext x u; dsimp [opValue]; cases x i <;> rfl

lemma hp_all {ι : Type} {n s : ℕ} (f : (ι → Bool) → Fin n → Bool)
    (h : ∀ j, HasProgram (fun x (_ : Unit) => f x j) s) : HasProgram f (n*s) := by
  induction n with
  | zero => exact ⟨.wire Fin.elim0, by funext x j; exact j.elim0, Nat.zero_le _⟩
  | succ n ih =>
    have ht := ih (fun x j => f x j.succ) (fun j => h j.succ)
    have hp := hp_pair (h 0) ht
    have hm := hp_map hp (Fin.cases (Sum.inl ()) Sum.inr)
    convert hp_mono hm (by nlinarith : s+n*s ≤ (n+1)*s) using 1
    funext x j; refine Fin.cases ?_ (fun j => ?_) j <;> rfl

lemma hp_all_finite {ι κ : Type} [Fintype κ] {s : ℕ}
    (f : (ι → Bool) → κ → Bool) (h : ∀ j, HasProgram (fun x (_ : Unit) => f x j) s) :
    HasProgram f (Fintype.card κ*s) := by
  have ht := hp_all (fun x j => f x ((Fintype.equivFin κ).symm j)) (fun j => h _)
  convert hp_map ht (Fintype.equivFin κ) using 1
  funext x j; simp

lemma hp_sum {ι : Type} (i : ι) {n s : ℕ}
    (f : (ι → Bool) → Fin n → Bool)
    (h : ∀ j, HasProgram (fun x (_ : Unit) => f x j) s) :
    HasProgram (fun x (_ : Unit) => ∑ j, f x j) (n*(s+4)+3) := by
  induction n with
  | zero => simpa using hp_const i false
  | succ n ih =>
    have ht := ih (fun x j => f x j.succ) (fun j => h j.succ)
    have hp := hp_add (h 0) ht
    convert hp_mono hp (by nlinarith : s+(n*(s+4)+3)+4 ≤ (n+1)*(s+4)+3) using 1
    funext x u; simp [Fin.sum_univ_succ]

lemma hp_prod {ι : Type} (i : ι) {n s : ℕ}
    (f : (ι → Bool) → Fin n → Bool)
    (h : ∀ j, HasProgram (fun x (_ : Unit) => f x j) s) :
    HasProgram (fun x (_ : Unit) => ∏ j, f x j) (n*(s+1)+3) := by
  induction n with
  | zero => simpa using hp_const i true
  | succ n ih =>
    have ht := ih (fun x j => f x j.succ) (fun j => h j.succ)
    have hp := hp_mul (h 0) ht
    convert hp_mono hp (by nlinarith : s+(n*(s+1)+3)+1 ≤ (n+1)*(s+1)+3) using 1
    funext x u; simp [Fin.prod_univ_succ]

lemma program_circuit {N M s : ℕ} {f : (Fin N → Bool) → Fin M → Bool}
    (hf : HasProgram f s) :
    ∃ G : BoolCircuit N M, G.WellFormed ∧ G.size ≤ s ∧ G.eval = f := by
  obtain ⟨p, hp, hc⟩ := hf
  let z := p.compile N Fin.val
  obtain ⟨hz, hg, ho, hv⟩ := compile_spec p N Fin.val (fun i => i.isLt)
  refine ⟨⟨z.1, z.2⟩, ⟨hg, ho⟩, ?_, ?_⟩
  · change z.1.length ≤ s; exact hz.trans_le hc
  · funext x j
    change (values (List.ofFn x) z.1).getD (z.2 j) false = f x j
    rw [hv _ (by simp)]
    have hx : (fun i : Fin N => (List.ofFn x).getD i.val false) = x := by
      funext i; simp [i.isLt]
    rw [hx, hp]


end RandomDimReduction.Channel.BooleanPrograms
end
end p2mFlat_Solutions_BooleanPrograms
-- END Solutions.BooleanPrograms
attribute [-simp] RandomDimReduction.Channel.BooleanPrograms.bool_false RandomDimReduction.Channel.BooleanPrograms.bool_true

-- BEGIN Solutions.BooleanGateCompiler
section p2mFlat_Solutions_BooleanGateCompiler

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open QAlgorithms Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def evaluateReversibleProgram {w : ℕ} (ops : List (ReversibleOp w)) : Bits w ≃ Bits w :=
  ops.foldl (fun p op => p.trans (reversibleOpEquiv op)) (Equiv.refl _)

lemma evaluateReversibleProgram_append {w : ℕ} (p q : List (ReversibleOp w)) :
    evaluateReversibleProgram (p++q)=(evaluateReversibleProgram p).trans (evaluateReversibleProgram q) := by
  have H : ∀ (q : List (ReversibleOp w)) (e : Bits w ≃ Bits w),
      q.foldl (fun p op => p.trans (reversibleOpEquiv op)) e =
      e.trans (evaluateReversibleProgram q) := by
    intro q
    induction q with
    | nil => intro e;rfl
    | cons op q ih =>
      intro e
      simp only [List.foldl_cons]
      rw [ih,show evaluateReversibleProgram (op::q)=
        (reversibleOpEquiv op).trans (evaluateReversibleProgram q) from by
          unfold evaluateReversibleProgram;rw [List.foldl_cons,ih];rfl]
      rfl
  unfold evaluateReversibleProgram at ⊢
  rw [List.foldl_append,H]
  rfl

/-- XOR a Boolean gate value into a separate target wire. -/
def booleanGateProgram {w : ℕ} (op : BoolOp) (a b t : Fin w) (ha : a≠t) (hb : b≠t) :
    List (ReversibleOp w) :=
  match op with
  | .and => [.bitAndXor a b t ha hb]
  | .or => [.bitXor a t ha,.bitXor b t hb,.bitAndXor a b t ha hb]
  | .not => [.bitNot t,.bitXor a t ha]

lemma booleanGateProgram_length {w : ℕ} (op : BoolOp) (a b t : Fin w) (ha : a≠t) (hb : b≠t) :
    (booleanGateProgram op a b t ha hb).length ≤ 3 := by cases op <;> simp [booleanGateProgram]

lemma booleanGateProgram_apply {w : ℕ} (op : BoolOp) (a b t : Fin w) (ha : a≠t) (hb : b≠t)
    (x : Bits w) :
    evaluateReversibleProgram (booleanGateProgram op a b t ha hb) x =
      Function.update x t (Bool.xor (BooleanPrograms.opValue op (x a) (x b)) (x t)) := by
  funext i
  by_cases hi : i=t
  · subst i
    cases op <;>
      simp only [booleanGateProgram,evaluateReversibleProgram,List.foldl_cons,List.foldl_nil,
        Equiv.trans_apply,Equiv.refl_apply,reversibleOpEquiv,notWireEquiv,xorWireEquiv,andXorWireEquiv,
        Equiv.coe_fn_mk,Function.update,ha,hb,
        BooleanPrograms.opValue]
    all_goals cases x a <;> cases x b <;> cases x t <;> rfl
  · cases op <;>
      simp [booleanGateProgram,evaluateReversibleProgram,reversibleOpEquiv,notWireEquiv,
        xorWireEquiv,andXorWireEquiv,Function.update,hi]

lemma booleanGateProgram_preserves {w : ℕ} (op : BoolOp) (a b t : Fin w) (ha : a≠t) (hb : b≠t)
    (x : Bits w) (i : Fin w) (hi : i≠t) :
    evaluateReversibleProgram (booleanGateProgram op a b t ha hb) x i=x i := by
  rw [booleanGateProgram_apply]
  simp [Function.update,hi]

lemma booleanGateProgram_zero_target {w : ℕ} (op : BoolOp) (a b t : Fin w) (ha : a≠t) (hb : b≠t)
    (x : Bits w) (ht : x t=false) :
    evaluateReversibleProgram (booleanGateProgram op a b t ha hb) x t=
      BooleanPrograms.opValue op (x a) (x b) := by
  rw [booleanGateProgram_apply]
  simp only [Function.update,ite_true]
  rw [ht]
  cases BooleanPrograms.opValue op (x a) (x b) <;> rfl

lemma reversibleOpEquiv_symm {w : ℕ} (op : ReversibleOp w) :
    (reversibleOpEquiv op).symm=reversibleOpEquiv op := by cases op <;> rfl

lemma evaluateReversibleProgram_reverse {w : ℕ} (ops : List (ReversibleOp w)) :
    evaluateReversibleProgram ops.reverse=(evaluateReversibleProgram ops).symm := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    rw [List.reverse_cons,evaluateReversibleProgram_append,ih]
    change (evaluateReversibleProgram ops).symm.trans (reversibleOpEquiv op)=_
    have hc : evaluateReversibleProgram (op::ops)=
        (reversibleOpEquiv op).trans (evaluateReversibleProgram ops) := by
      have h := evaluateReversibleProgram_append [op] ops
      exact h
    rw [hc,Equiv.symm_trans,reversibleOpEquiv_symm]

lemma evaluateReversibleProgram_uncompute {w : ℕ} (ops : List (ReversibleOp w)) (x : Bits w) :
    evaluateReversibleProgram ops.reverse (evaluateReversibleProgram ops x)=x := by
  rw [evaluateReversibleProgram_reverse,Equiv.symm_apply_apply]

lemma evaluateReversibleProgram_cons {w : ℕ} (op : ReversibleOp w) (ops : List (ReversibleOp w)) :
    evaluateReversibleProgram (op::ops)=(reversibleOpEquiv op).trans (evaluateReversibleProgram ops) :=
  evaluateReversibleProgram_append [op] ops

def reversibleOpBounded {w : ℕ} (q : ℕ) : ReversibleOp w → Prop
  | .bitNot t => t.val < q
  | .bitXor a t _ => a.val < q ∧ t.val < q
  | .bitAndXor a b t _ _ => a.val < q ∧ b.val < q ∧ t.val < q

lemma reversibleOp_preserves_above {w q : ℕ} (op : ReversibleOp w) (h : reversibleOpBounded q op)
    (x : Bits w) (i : Fin w) (hi : q ≤ i.val) : reversibleOpEquiv op x i=x i := by
  cases op with
  | bitNot t =>
    have ht : i≠t := by intro he;subst i;exact (not_lt_of_ge hi) h
    simp [reversibleOpEquiv,notWireEquiv,Function.update,ht]
  | bitXor a t hat =>
    have ht : i≠t := by intro he;subst i;exact (not_lt_of_ge hi) h.2
    simp [reversibleOpEquiv,xorWireEquiv,Function.update,ht]
  | bitAndXor a b t hat hbt =>
    have ht : i≠t := by intro he;subst i;exact (not_lt_of_ge hi) h.2.2
    simp [reversibleOpEquiv,andXorWireEquiv,Function.update,ht]

lemma reversibleOp_congr_below {w q : ℕ} (op : ReversibleOp w) (h : reversibleOpBounded q op)
    (x y : Bits w) (hxy : ∀ i : Fin w,i.val < q → x i=y i)
    (i : Fin w) (hi : i.val < q) : reversibleOpEquiv op x i=reversibleOpEquiv op y i := by
  cases op with
  | bitNot t =>
    have ht := hxy t h
    simp [reversibleOpEquiv,notWireEquiv,Function.update,ht,hxy i hi]
  | bitXor a t hat =>
    have ha := hxy a h.1
    have ht := hxy t h.2
    simp [reversibleOpEquiv,xorWireEquiv,Function.update,ha,ht,hxy i hi]
  | bitAndXor a b t hat hbt =>
    have ha := hxy a h.1
    have hb := hxy b h.2.1
    have ht := hxy t h.2.2
    simp [reversibleOpEquiv,andXorWireEquiv,Function.update,ha,hb,ht,hxy i hi]

lemma reversibleProgram_preserves_above {w q : ℕ} (ops : List (ReversibleOp w))
    (h : ∀ op ∈ ops,reversibleOpBounded q op) (x : Bits w) (i : Fin w) (hi : q ≤ i.val) :
    evaluateReversibleProgram ops x i=x i := by
  induction ops generalizing x with
  | nil => rfl
  | cons op ops ih =>
    rw [evaluateReversibleProgram_cons,Equiv.trans_apply,
      ih (fun g hg => h g (List.mem_cons_of_mem _ hg)),reversibleOp_preserves_above op (h op (by simp)) x i hi]

lemma reversibleProgram_congr_below {w q : ℕ} (ops : List (ReversibleOp w))
    (h : ∀ op ∈ ops,reversibleOpBounded q op) (x y : Bits w)
    (hxy : ∀ i : Fin w,i.val < q → x i=y i) (i : Fin w) (hi : i.val < q) :
    evaluateReversibleProgram ops x i=evaluateReversibleProgram ops y i := by
  induction ops generalizing x y with
  | nil => exact hxy i hi
  | cons op ops ih =>
    rw [evaluateReversibleProgram_cons,Equiv.trans_apply,Equiv.trans_apply]
    exact ih (fun g hg => h g (List.mem_cons_of_mem _ hg)) _ _
      (reversibleOp_congr_below op (h op (by simp)) x y hxy) 

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_BooleanGateCompiler
-- END Solutions.BooleanGateCompiler

-- BEGIN Solutions.BooleanCircuitCompiler
section p2mFlat_Solutions_BooleanCircuitCompiler

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open QAlgorithms Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma boolean_good_cons_head {N : ℕ} {g : BoolGate} {gs : List BoolGate}
    (h : BooleanPrograms.Good N (g::gs)) : g.a < N ∧ (g.op=BoolOp.not ∨ g.b < N) := by
  simpa using h ⟨0,by simp⟩

lemma boolean_good_cons_tail {N : ℕ} {g : BoolGate} {gs : List BoolGate}
    (h : BooleanPrograms.Good N (g::gs)) : BooleanPrograms.Good (N+1) gs := by
  intro k
  simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h k.succ

def effectiveSecondInput (g : BoolGate) : ℕ := if g.op=BoolOp.not then g.a else g.b

lemma effectiveSecondInput_lt {N : ℕ} (g : BoolGate)
    (h : g.a < N ∧ (g.op=BoolOp.not ∨ g.b < N)) : effectiveSecondInput g < N := by
  unfold effectiveSecondInput
  split_ifs with hn
  · exact h.1
  · exact h.2.resolve_left hn

lemma effectiveSecondInput_value (g : BoolGate) (xs : List Bool) :
    BooleanPrograms.opValue g.op (xs.getD g.a false) (xs.getD (effectiveSecondInput g) false)=g.value xs := by
  cases hg : g.op <;> simp [effectiveSecondInput,BooleanPrograms.opValue,BoolGate.value,hg]

def booleanListProgram {w : ℕ} (N : ℕ) (gs : List BoolGate)
    (h : BooleanPrograms.Good N gs) (hf : N+gs.length ≤ w) : List (ReversibleOp w) :=
  match gs with
  | [] => []
  | g::gs =>
    have hh := boolean_good_cons_head h
    have hb := effectiveSecondInput_lt g hh
    let a : Fin w := ⟨g.a,by simp only [List.length_cons] at hf;omega⟩
    let b : Fin w := ⟨effectiveSecondInput g,by simp only [List.length_cons] at hf;omega⟩
    let t : Fin w := ⟨N,by simp only [List.length_cons] at hf;omega⟩
    booleanGateProgram g.op a b t (by intro he;have := congrArg Fin.val he;dsimp [a,t] at this;omega)
      (by intro he;have := congrArg Fin.val he;dsimp [b,t] at this;omega) ++
      booleanListProgram (N+1) gs (boolean_good_cons_tail h) (by simp only [List.length_cons] at hf;omega)

lemma booleanListProgram_length {w N : ℕ} (gs : List BoolGate)
    (h : BooleanPrograms.Good N gs) (hf : N+gs.length ≤ w) :
    (booleanListProgram N gs h hf).length ≤ 3*gs.length := by
  induction gs generalizing N with
  | nil => simp [booleanListProgram]
  | cons g gs ih =>
    simp only [booleanListProgram,List.length_append,List.length_cons]
    have hh := booleanGateProgram_length g.op
      (⟨g.a,by have := (boolean_good_cons_head h).1;simp only [List.length_cons] at hf;omega⟩:Fin w)
      (⟨effectiveSecondInput g,by have := effectiveSecondInput_lt g (boolean_good_cons_head h);simp only [List.length_cons] at hf;omega⟩:Fin w)
      (⟨N,by simp only [List.length_cons] at hf;omega⟩:Fin w)
    have ht := ih (N:=N+1) (boolean_good_cons_tail h) (by simp only [List.length_cons] at hf;omega)
    have hh' := hh (by intro he;have := congrArg Fin.val he;have := (boolean_good_cons_head h).1;dsimp at *;omega)
      (by intro he;have := congrArg Fin.val he;have := effectiveSecondInput_lt g (boolean_good_cons_head h);dsimp at *;omega)
    omega

def padBooleanValues (w : ℕ) (xs : List Bool) : Bits w := fun i => xs.getD i.val false

lemma booleanGateProgram_pad {w N : ℕ} (g : BoolGate) (xs : List Bool) (hx : xs.length=N)
    (hh : g.a < N ∧ (g.op=BoolOp.not ∨ g.b < N)) (hN : N < w) :
    evaluateReversibleProgram (booleanGateProgram g.op
      (⟨g.a,lt_trans hh.1 hN⟩:Fin w)
      (⟨effectiveSecondInput g,lt_trans (effectiveSecondInput_lt g hh) hN⟩:Fin w)
      (⟨N,hN⟩:Fin w) (by intro h;have := congrArg Fin.val h;dsimp at this;omega)
      (by intro h;have he := congrArg Fin.val h;change effectiveSecondInput g=N at he;have := effectiveSecondInput_lt g hh;omega))
      (padBooleanValues w xs)=padBooleanValues w (xs++[g.value xs]) := by
  rw [booleanGateProgram_apply]
  funext i
  by_cases hi : i.val=N
  · have hit : i=(⟨N,hN⟩:Fin w) := Fin.ext hi
    subst i
    simp only [Function.update_self,padBooleanValues]
    rw [effectiveSecondInput_value,List.getD_eq_default xs false (by omega),Bool.xor_false]
    rw [List.getD_append_right xs _ false N (by omega)]
    simp [hx]
  · rw [Function.update_of_ne (by intro he;exact hi (congrArg Fin.val he))]
    dsimp only [padBooleanValues]
    by_cases hil : i.val < xs.length
    · exact (List.getD_append xs _ false i.val hil).symm
    · rw [List.getD_eq_default xs false (by omega),List.getD_eq_default (xs++[g.value xs]) false (by simp only [List.length_append,List.length_singleton];omega)]

lemma booleanListProgram_pad {w N : ℕ} (gs : List BoolGate)
    (h : BooleanPrograms.Good N gs) (hf : N+gs.length ≤ w)
    (xs : List Bool) (hx : xs.length=N) :
    evaluateReversibleProgram (booleanListProgram N gs h hf) (padBooleanValues w xs)=
      padBooleanValues w (BooleanPrograms.values xs gs) := by
  induction gs generalizing N xs with
  | nil => rfl
  | cons g gs ih =>
    rw [booleanListProgram,evaluateReversibleProgram_append,Equiv.trans_apply]
    rw [booleanGateProgram_pad g xs hx (boolean_good_cons_head h)]
    exact ih (N:=N+1) (boolean_good_cons_tail h) _ (xs++[g.value xs]) (by simp [hx])

lemma booleanGateProgram_bounded {w q : ℕ} (op : BoolOp) (a b t : Fin w)
    (ha : a≠t) (hb : b≠t) (haq : a.val < q) (hbq : b.val < q) (htq : t.val < q) :
    ∀ g ∈ booleanGateProgram op a b t ha hb,reversibleOpBounded q g := by
  cases op <;> simp [booleanGateProgram,reversibleOpBounded,haq,hbq,htq]

lemma booleanListProgram_bounded {w N : ℕ} (gs : List BoolGate)
    (h : BooleanPrograms.Good N gs) (hf : N+gs.length ≤ w) :
    ∀ op ∈ booleanListProgram N gs h hf,reversibleOpBounded (N+gs.length) op := by
  induction gs generalizing N with
  | nil => simp [booleanListProgram]
  | cons g gs ih =>
    intro op hop
    rw [booleanListProgram,List.mem_append] at hop
    rcases hop with hop|hop
    · apply booleanGateProgram_bounded _ _ _ _ _ _ _ _ _ op hop
      · have := (boolean_good_cons_head h).1;simp only [List.length_cons];omega
      · have := effectiveSecondInput_lt g (boolean_good_cons_head h);simp only [List.length_cons];omega
      · simp only [List.length_cons];omega
    · have ht := ih (N:=N+1) (boolean_good_cons_tail h) (by simp only [List.length_cons] at hf;omega) op hop
      simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ht

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_BooleanCircuitCompiler
-- END Solutions.BooleanCircuitCompiler

-- BEGIN Solutions.BooleanUncomputation
section p2mFlat_Solutions_BooleanUncomputation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def copyWireProgram {w m : ℕ} (src : Fin m → Fin w) (dst : Fin m ↪ Fin w)
    (hd : ∀ j k,src j≠dst k) (ks : List (Fin m)) : List (ReversibleOp w) :=
  ks.map (fun j => .bitXor (src j) (dst j) (hd j j))

lemma copyWireProgram_preserves {w m : ℕ} (src : Fin m → Fin w) (dst : Fin m ↪ Fin w)
    (hd : ∀ j k,src j≠dst k) (ks : List (Fin m)) (x : Bits w) (i : Fin w)
    (hi : ∀ j ∈ ks,i≠dst j) :
    evaluateReversibleProgram (copyWireProgram src dst hd ks) x i=x i := by
  induction ks generalizing x with
  | nil => rfl
  | cons k ks ih =>
    simp only [copyWireProgram,List.map_cons,evaluateReversibleProgram_cons,Equiv.trans_apply]
    change evaluateReversibleProgram (copyWireProgram src dst hd ks)
      (reversibleOpEquiv (.bitXor (src k) (dst k) (hd k k)) x) i=_
    rw [ih _ (fun j hj => hi j (List.mem_cons_of_mem _ hj))]
    simp [reversibleOpEquiv,xorWireEquiv,Function.update,hi k (by simp)]

lemma copyWireProgram_target {w m : ℕ} (src : Fin m → Fin w) (dst : Fin m ↪ Fin w)
    (hd : ∀ j k,src j≠dst k) (ks : List (Fin m)) (hk : ks.Nodup) (x : Bits w) (j : Fin m) :
    evaluateReversibleProgram (copyWireProgram src dst hd ks) x (dst j)=
      if j ∈ ks then Bool.xor (x (src j)) (x (dst j)) else x (dst j) := by
  induction ks generalizing x with
  | nil => simp [copyWireProgram,evaluateReversibleProgram]
  | cons k ks ih =>
    simp only [copyWireProgram,List.map_cons,evaluateReversibleProgram_cons,Equiv.trans_apply]
    change evaluateReversibleProgram (copyWireProgram src dst hd ks)
      (reversibleOpEquiv (.bitXor (src k) (dst k) (hd k k)) x) (dst j)=_
    rw [ih (List.nodup_cons.mp hk).2]
    have hsrc : reversibleOpEquiv (.bitXor (src k) (dst k) (hd k k)) x (src j)=x (src j) := by
      simp [reversibleOpEquiv,xorWireEquiv,Function.update,hd j k]
    rw [hsrc]
    by_cases hj : j=k
    · subst k
      have hnot := (List.nodup_cons.mp hk).1
      simp [hnot,reversibleOpEquiv,xorWireEquiv,Function.update]
    · have hdst : dst j≠dst k := fun he => hj (dst.injective he)
      simp [hj,reversibleOpEquiv,xorWireEquiv,Function.update,hdst]

lemma copyWireProgram_length {w m : ℕ} (src : Fin m → Fin w) (dst : Fin m ↪ Fin w)
    (hd : ∀ j k,src j≠dst k) (ks : List (Fin m)) :
    (copyWireProgram src dst hd ks).length=ks.length := List.length_map _

/-- Compute, copy the selected results, and reverse the computation. -/
def cleanCopyProgram {w m : ℕ} (ops : List (ReversibleOp w))
    (src : Fin m → Fin w) (dst : Fin m ↪ Fin w) (hd : ∀ j k,src j≠dst k) : List (ReversibleOp w) :=
  ops++copyWireProgram src dst hd (List.finRange m)++ops.reverse

lemma cleanCopyProgram_length {w m : ℕ} (ops : List (ReversibleOp w))
    (src : Fin m → Fin w) (dst : Fin m ↪ Fin w) (hd : ∀ j k,src j≠dst k) :
    (cleanCopyProgram ops src dst hd).length=2*ops.length+m := by
  simp [cleanCopyProgram,copyWireProgram,Nat.two_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

lemma cleanCopyProgram_below {w m q : ℕ} (ops : List (ReversibleOp w))
    (hops : ∀ op ∈ ops,reversibleOpBounded q op)
    (src : Fin m → Fin w) (dst : Fin m ↪ Fin w) (hd : ∀ j k,src j≠dst k)
    (hDst : ∀ j,q ≤ (dst j).val) (x : Bits w) (i : Fin w) (hi : i.val < q) :
    evaluateReversibleProgram (cleanCopyProgram ops src dst hd) x i=x i := by
  let z := evaluateReversibleProgram ops x
  have hcopy : ∀ i : Fin w,i.val < q →
      evaluateReversibleProgram (copyWireProgram src dst hd (List.finRange m)) z i=z i := by
    intro i hi
    apply copyWireProgram_preserves
    intro j hj he
    have := hDst j
    have hv := congrArg Fin.val he
    omega
  have hr : ∀ op ∈ ops.reverse,reversibleOpBounded q op := by simpa using hops
  simp only [cleanCopyProgram,evaluateReversibleProgram_append,Equiv.trans_apply]
  rw [reversibleProgram_congr_below ops.reverse hr _ z hcopy i hi]
  exact congrFun (evaluateReversibleProgram_uncompute ops x) i

lemma cleanCopyProgram_target {w m q : ℕ} (ops : List (ReversibleOp w))
    (hops : ∀ op ∈ ops,reversibleOpBounded q op)
    (src : Fin m → Fin w) (dst : Fin m ↪ Fin w) (hd : ∀ j k,src j≠dst k)
    (hDst : ∀ j,q ≤ (dst j).val) (x : Bits w) (j : Fin m) :
    evaluateReversibleProgram (cleanCopyProgram ops src dst hd) x (dst j)=
      Bool.xor (evaluateReversibleProgram ops x (src j)) (x (dst j)) := by
  have hr : ∀ op ∈ ops.reverse,reversibleOpBounded q op := by simpa using hops
  simp only [cleanCopyProgram,evaluateReversibleProgram_append,Equiv.trans_apply]
  rw [reversibleProgram_preserves_above ops.reverse hr _ (dst j) (hDst j),
    copyWireProgram_target src dst hd _ (List.nodup_finRange m)]
  simp only [List.mem_finRange,if_true]
  rw [reversibleProgram_preserves_above ops hops x (dst j) (hDst j)]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_BooleanUncomputation
-- END Solutions.BooleanUncomputation

-- BEGIN Solutions.BooleanComputeCircuit
section p2mFlat_Solutions_BooleanComputeCircuit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open QAlgorithms Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def booleanOutputSource {n m : ℕ} (C : BoolCircuit n m) (hC : C.WellFormed) :
    Fin m → Fin (n+C.size+m) := fun j => ⟨C.outputs j,by have := hC.2 j;change C.outputs j < n+C.gates.length+m;omega⟩

def booleanOutputTarget {n m : ℕ} (C : BoolCircuit n m) : Fin m ↪ Fin (n+C.size+m) where
  toFun j := ⟨n+C.size+j.val,by omega⟩
  inj' j k h := by apply Fin.ext;have := congrArg Fin.val h;dsimp at this;omega

lemma booleanSourceTarget_disjoint {n m : ℕ} (C : BoolCircuit n m) (hC : C.WellFormed) :
    ∀ j k,booleanOutputSource C hC j≠booleanOutputTarget C k := by
  intro j k he
  have hv := congrArg Fin.val he
  have hc := hC.2 j
  change C.outputs j=n+C.gates.length+k.val at hv
  omega

def booleanComputeProgram {n m : ℕ} (C : BoolCircuit n m) (hC : C.WellFormed) :
    List (ReversibleOp (n+C.size+m)) :=
  cleanCopyProgram (booleanListProgram n C.gates hC.1 (by dsimp [BoolCircuit.size];omega))
    (booleanOutputSource C hC) (booleanOutputTarget C) (booleanSourceTarget_disjoint C hC)

lemma booleanComputeProgram_length {n m : ℕ} (C : BoolCircuit n m) (hC : C.WellFormed) :
    (booleanComputeProgram C hC).length ≤ 6*C.size+m := by
  rw [booleanComputeProgram,cleanCopyProgram_length]
  have h := booleanListProgram_length (w:=n+C.size+m) C.gates hC.1 (by dsimp [BoolCircuit.size];omega)
  change _ ≤ 6*C.gates.length+m
  omega

lemma booleanComputeProgram_workspace {n m : ℕ} (C : BoolCircuit n m) (hC : C.WellFormed)
    (x : Bits n) (i : Fin (n+C.size+m)) (hi : i.val < n+C.size) :
    evaluateReversibleProgram (booleanComputeProgram C hC) (padBooleanValues _ (List.ofFn x)) i=
      padBooleanValues _ (List.ofFn x) i := by
  apply cleanCopyProgram_below _ (booleanListProgram_bounded _ _ _) _ _ _ _ _ i hi
  intro j
  change n+C.size ≤ n+C.size+j.val
  omega

lemma booleanComputeProgram_result {n m : ℕ} (C : BoolCircuit n m) (hC : C.WellFormed)
    (x : Bits n) (j : Fin m) :
    evaluateReversibleProgram (booleanComputeProgram C hC) (padBooleanValues _ (List.ofFn x))
      (booleanOutputTarget C j)=C.eval x j := by
  rw [booleanComputeProgram,cleanCopyProgram_target _ (booleanListProgram_bounded _ _ _)]
  · rw [booleanListProgram_pad _ _ _ _ (by simp)]
    change Bool.xor ((BooleanPrograms.values (List.ofFn x) C.gates).getD (C.outputs j) false)
      ((List.ofFn x).getD (n+C.size+j.val) false)=C.eval x j
    rw [List.getD_eq_default (List.ofFn x) false (by simp only [List.length_ofFn];omega),Bool.xor_false]
    rfl
  · intro k
    change n+C.size ≤ n+C.size+k.val
    omega

def booleanComputeOutput {n m : ℕ} (C : BoolCircuit n m) : Fin (n+m) ↪ Fin (n+C.size+m) where
  toFun i := if h : i.val < n then ⟨i.val,by omega⟩ else ⟨n+C.size+(i.val-n),by omega⟩
  inj' i j hij := by
    apply Fin.ext
    have hv := congrArg Fin.val hij
    dsimp only at hv
    by_cases hi : i.val < n <;> by_cases hj : j.val < n <;>
      simp [hi,hj] at hv <;> omega

abbrev booleanComputeCircuit {n m : ℕ} (C : BoolCircuit n m) (hC : C.WellFormed) : Circuit n (n+m) where
  wires := n+C.size+m
  input_fits := by omega
  output := booleanComputeOutput C
  gates := (booleanComputeProgram C hC).flatMap compileReversibleOp

lemma booleanComputeCircuit_size {n m : ℕ} (C : BoolCircuit n m) (hC : C.WellFormed) :
    circuitSize (booleanComputeCircuit C hC) ≤ n+31*C.size+6*m := by
  have h := compileReversibleProgram_length (booleanComputeProgram C hC)
  have h' := booleanComputeProgram_length C hC
  change n+C.size+m+( (booleanComputeProgram C hC).flatMap compileReversibleOp).length ≤ _
  omega

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_BooleanComputeCircuit
-- END Solutions.BooleanComputeCircuit

-- BEGIN Solutions.ClassicalCircuitSemantics
section p2mFlat_Solutions_ClassicalCircuitSemantics

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma basisPermutation_mul_rect {a b : Type} [Fintype a] [DecidableEq a]
    (e : a ≃ a) (A : Matrix a b ℂ) :
    (basisPermutationUnitary e : Op a)*A = A.submatrix e.symm id := by
  ext x y
  simp only [Matrix.mul_apply,basisPermutationUnitary_apply,ite_mul,one_mul,zero_mul,
    ← e.symm_apply_eq,Matrix.submatrix_apply,id_eq]
  simp

lemma permutationCircuit_embedding {a b : ℕ} (C : Circuit a b) (p : Bits C.wires ≃ Bits C.wires)
    (hU : circuitUnitary C=(basisPermutationUnitary p : Op (Bits C.wires)))
    (x : Bits C.wires) (y : Bits a) :
    (circuitUnitary C*inputEmbedding C) x y=if x=p (padInput C y) then 1 else 0 := by
  rw [hU,basisPermutation_mul_rect]
  simp only [Matrix.submatrix_apply,id_eq,inputEmbedding_eq,p.symm_apply_eq]

/-- A permutation circuit with a fixed discarded register acts coherently on all matrices. -/
lemma permutationCircuit_channel {a b : ℕ} (C : Circuit a b) (p : Bits C.wires ≃ Bits C.wires)
    (hU : circuitUnitary C=(basisPermutationUnitary p : Op (Bits C.wires)))
    (f : Bits a ↪ Bits b) (e₀ : Environment C → Bool)
    (hf : ∀ x,splitOutput C (p (padInput C x))=(f x,e₀)) (X : Op (Bits a)) :
    circuitChannel C X=inclusionMatrix f*X*(inclusionMatrix f)ᴴ := by
  have hK (e : Environment C → Bool) : circuitKraus C e=if e=e₀ then inclusionMatrix f else 0 := by
    ext z y
    rw [circuitKraus,Matrix.submatrix_apply,id_eq,permutationCircuit_embedding C p hU]
    have he : (splitOutput C).symm (z,e)=p (padInput C y) ↔ z=f y ∧ e=e₀ := by
      rw [← (splitOutput C).apply_eq_iff_eq,Equiv.apply_symm_apply,hf y,Prod.mk.injEq]
    simp only [he,inclusionMatrix]
    split_ifs <;> simp_all [inclusionMatrix]
  rw [circuitChannel_kraus]
  simp only [hK]
  rw [Finset.sum_eq_single e₀]
  · simp
  · intro e he hne
    simp only [if_neg hne,Matrix.zero_mul,Matrix.conjTranspose_zero]
  · simp

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ClassicalCircuitSemantics
-- END Solutions.ClassicalCircuitSemantics

-- BEGIN Solutions.BooleanComputeSemantics
section p2mFlat_Solutions_BooleanComputeSemantics

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def booleanAppendedOutput {n m : ℕ} (C : BoolCircuit n m) (x : Bits n) : Bits (n+m) :=
  fun i => if h : i.val < n then x ⟨i.val,h⟩ else C.eval x ⟨i.val-n,by omega⟩

def booleanOutputEmbedding {n m : ℕ} (C : BoolCircuit n m) : Bits n ↪ Bits (n+m) where
  toFun := booleanAppendedOutput C
  inj' x y he := by
    funext i
    have h := congrFun he (i.castAdd m)
    simpa [booleanAppendedOutput,i.isLt] using h

lemma booleanComputeCircuit_padInput {n m : ℕ} (C : BoolCircuit n m) (hC : C.WellFormed) (x : Bits n) :
    padInput (booleanComputeCircuit C hC) x=padBooleanValues (n+C.size+m) (List.ofFn x) := by
  funext i
  dsimp only [padInput,padBooleanValues]
  by_cases hi : i.val < n
  · simp [hi]
  · rw [dif_neg hi]
    exact (List.getD_eq_default (List.ofFn x) false (by simp only [List.length_ofFn];omega)).symm

lemma booleanComputeCircuit_output {n m : ℕ} (C : BoolCircuit n m) (hC : C.WellFormed)
    (x : Bits n) (j : Fin (n+m)) :
    evaluateReversibleProgram (booleanComputeProgram C hC) (padInput (booleanComputeCircuit C hC) x)
      (booleanComputeOutput C j)=booleanAppendedOutput C x j := by
  rw [booleanComputeCircuit_padInput]
  by_cases hj : j.val < n
  · have he : booleanComputeOutput C j=(⟨j.val,by omega⟩:Fin (n+C.size+m)) := by
      simp [booleanComputeOutput,hj]
    rw [he,booleanComputeProgram_workspace C hC x _ (by change j.val < n+C.size;omega)]
    simp [padBooleanValues,booleanAppendedOutput,hj]
  · let j' : Fin m := ⟨j.val-n,by omega⟩
    have he : booleanComputeOutput C j=booleanOutputTarget C j' := by
      simp [booleanComputeOutput,booleanOutputTarget,hj,j']
    rw [he,booleanComputeProgram_result]
    simp [booleanAppendedOutput,hj,j']

lemma booleanComputeCircuit_environment {n m : ℕ} (C : BoolCircuit n m) (hC : C.WellFormed)
    (x : Bits n) (t : Environment (booleanComputeCircuit C hC)) :
    evaluateReversibleProgram (booleanComputeProgram C hC) (padInput (booleanComputeCircuit C hC) x) t.val=false := by
  have hn : n ≤ t.val.val := by
    by_contra hh
    have ht : t.val.val < n := by omega
    let j : Fin (n+m) := ⟨t.val.val,by omega⟩
    apply t.property j
    change booleanComputeOutput C j=t.val
    apply Fin.ext
    simp [booleanComputeOutput,j,ht]
  have hq : t.val.val < n+C.size := by
    by_contra hh
    have ht : n+C.size ≤ t.val.val := by omega
    let j : Fin (n+m) := ⟨n+(t.val.val-(n+C.size)),by have htw : t.val.val < n+C.size+m := t.val.isLt;omega⟩
    apply t.property j
    change booleanComputeOutput C j=t.val
    apply Fin.ext
    have hj : ¬ (j.val < n) := by dsimp [j];omega
    simp [booleanComputeOutput,j,hj]
    omega
  rw [booleanComputeCircuit_padInput,booleanComputeProgram_workspace C hC x t.val hq]
  exact List.getD_eq_default _ _ (by simpa only [List.length_ofFn] using hn)

lemma booleanComputeCircuit_channel {n m : ℕ} (C : BoolCircuit n m) (hC : C.WellFormed) (X : Op (Bits n)) :
    circuitChannel (booleanComputeCircuit C hC) X=
      inclusionMatrix (booleanOutputEmbedding C)*X*(inclusionMatrix (booleanOutputEmbedding C))ᴴ := by
  have hU : circuitUnitary (booleanComputeCircuit C hC)=
      (basisPermutationUnitary (evaluateReversibleProgram (booleanComputeProgram C hC)) : Op (Bits (n+C.size+m))) :=
    compileReversibleProgram_unitary _
  refine permutationCircuit_channel (booleanComputeCircuit C hC)
    (evaluateReversibleProgram (booleanComputeProgram C hC)) hU (booleanOutputEmbedding C) (fun _ => false) ?_ X
  intro x
  apply Prod.ext
  · funext i
    exact booleanComputeCircuit_output C hC x i
  · funext t
    exact booleanComputeCircuit_environment C hC x t

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_BooleanComputeSemantics
-- END Solutions.BooleanComputeSemantics

-- BEGIN Solutions.BooleanOracle
section p2mFlat_Solutions_BooleanOracle

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open QAlgorithms
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def booleanOracleState {n m : ℕ} (C : BoolCircuit n m) (x : Bits n) (y : Bits m) : Bits (n+C.size+m) :=
  fun i => if h : i.val < n then x ⟨i.val,h⟩ else
    if h' : i.val < n+C.size then false else y ⟨i.val-(n+C.size),by omega⟩

lemma booleanOracleState_below {n m : ℕ} (C : BoolCircuit n m) (x : Bits n) (y : Bits m)
    (i : Fin (n+C.size+m)) (hi : i.val < n+C.size) :
    booleanOracleState C x y i=padBooleanValues _ (List.ofFn x) i := by
  dsimp only [booleanOracleState,padBooleanValues]
  by_cases hin : i.val < n
  · simp [hin]
  · rw [dif_neg hin,dif_pos hi]
    exact (List.getD_eq_default (List.ofFn x) false (by simp only [List.length_ofFn];omega)).symm

lemma booleanOracleState_target {n m : ℕ} (C : BoolCircuit n m) (x : Bits n) (y : Bits m) (j : Fin m) :
    booleanOracleState C x y (booleanOutputTarget C j)=y j := by
  have hn : ¬ (n+C.size+j.val < n) := by omega
  have hq : ¬ (n+C.size+j.val < n+C.size) := by omega
  simp [booleanOracleState,booleanOutputTarget,hn,hq]

lemma booleanComputeProgram_oracle {n m : ℕ} (C : BoolCircuit n m) (hC : C.WellFormed)
    (x : Bits n) (y : Bits m) :
    evaluateReversibleProgram (booleanComputeProgram C hC) (booleanOracleState C x y)=
      booleanOracleState C x (fun j => Bool.xor (C.eval x j) (y j)) := by
  let P := booleanListProgram (w:=n+C.size+m) n C.gates hC.1 (by dsimp [BoolCircuit.size];omega)
  have hP : ∀ op ∈ P,reversibleOpBounded (n+C.size) op := booleanListProgram_bounded _ _ _
  have hDst (j : Fin m) : n+C.size ≤ (booleanOutputTarget C j).val := by dsimp [booleanOutputTarget];omega
  funext i
  by_cases hi : i.val < n+C.size
  · have h := cleanCopyProgram_below P hP (booleanOutputSource C hC) (booleanOutputTarget C)
      (booleanSourceTarget_disjoint C hC) hDst (booleanOracleState C x y) i hi
    change evaluateReversibleProgram (cleanCopyProgram P _ _ _) _ i=_
    rw [h,booleanOracleState_below C x y i hi,booleanOracleState_below C x _ i hi]
  · let j : Fin m := ⟨i.val-(n+C.size),by have := i.isLt;omega⟩
    have he : i=booleanOutputTarget C j := by apply Fin.ext;dsimp [booleanOutputTarget,j];omega
    have hsrc : (booleanOutputSource C hC j).val < n+C.size := hC.2 j
    have hforward : evaluateReversibleProgram P (booleanOracleState C x y) (booleanOutputSource C hC j)=C.eval x j := by
      rw [reversibleProgram_congr_below P hP _ (padBooleanValues _ (List.ofFn x))
        (booleanOracleState_below C x y) _ hsrc]
      rw [show P=booleanListProgram n C.gates hC.1 (by dsimp [BoolCircuit.size];omega) from rfl,
        booleanListProgram_pad _ _ _ _ (by simp)]
      rfl
    rw [he]
    change evaluateReversibleProgram (cleanCopyProgram P _ _ _) _ _=_
    rw [cleanCopyProgram_target P hP _ _ _ hDst,hforward,booleanOracleState_target,booleanOracleState_target]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_BooleanOracle
-- END Solutions.BooleanOracle

-- BEGIN Solutions.UnitaryExtension
section p2mFlat_Solutions_UnitaryExtension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

variable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

/-- Extend a unitary on an isometrically embedded subspace by the identity. -/
def unitaryExtensionMatrix (P : Matrix b a ℂ) (U : Op a) : Op b :=
  P*U*Pᴴ+(1-P*Pᴴ)

lemma unitaryExtensionMatrix_unitary (P : Matrix b a ℂ) (hP : Pᴴ*P=1)
    (U : Matrix.unitaryGroup a ℂ) :
    (unitaryExtensionMatrix P U)ᴴ*unitaryExtensionMatrix P U=1 := by
  have hU : (U : Op a)ᴴ*(U : Op a)=1 := U.property.1
  let Q : Op b := 1-P*Pᴴ
  let A : Op b := P*(U : Op a)*Pᴴ
  have hQP : Q*P=0 := by
    dsimp only [Q]
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hP,Matrix.mul_one,sub_self]
  have hPQ : Pᴴ*Q=0 := by
    dsimp only [Q]
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hP,Matrix.one_mul,sub_self]
  have hQstar : Qᴴ=Q := by
    simp only [Q,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have hQQ : Q*Q=Q := by
    change Q*(1-P*Pᴴ)=Q
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hQP,Matrix.zero_mul,sub_zero]
  have hQA : Q*A=0 := by
    dsimp only [A]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hQP,Matrix.zero_mul,Matrix.zero_mul]
  have hAQ : Aᴴ*Q=0 := by
    dsimp only [A]
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc,Matrix.mul_assoc,hPQ,Matrix.mul_zero,Matrix.mul_zero]
  have hAA : Aᴴ*A=P*Pᴴ := by
    dsimp only [A]
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc
      _ = P*(U : Op a)ᴴ*(Pᴴ*P)*(U : Op a)*Pᴴ := by simp only [Matrix.mul_assoc]
      _ = P*Pᴴ := by
        rw [hP,Matrix.mul_one,Matrix.mul_assoc P (U : Op a)ᴴ (U : Op a),
          hU,Matrix.mul_one]
  change (A+Q)ᴴ*(A+Q)=1
  rw [Matrix.conjTranspose_add,hQstar,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
    hAA,hAQ,hQA,hQQ]
  dsimp only [Q]
  abel

def unitaryExtension (P : Matrix b a ℂ) (hP : Pᴴ*P=1)
    (U : Matrix.unitaryGroup a ℂ) : Matrix.unitaryGroup b ℂ :=
  ⟨unitaryExtensionMatrix P U,unitaryExtensionMatrix_unitary P hP U,
    mul_eq_one_comm.mp (unitaryExtensionMatrix_unitary P hP U)⟩

lemma unitaryExtension_intertwines (P : Matrix b a ℂ) (hP : Pᴴ*P=1)
    (U : Op a) : unitaryExtensionMatrix P U*P=P*U := by
  unfold unitaryExtensionMatrix
  rw [Matrix.add_mul,Matrix.mul_assoc, hP,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_assoc,hP,Matrix.mul_one,sub_self,add_zero]

lemma unitaryExtension_on_orthogonal (P : Matrix b a ℂ) (U : Op a)
    (x : b → ℂ) (hx : Pᴴ*ᵥx=0) : unitaryExtensionMatrix P U*ᵥx=x := by
  unfold unitaryExtensionMatrix
  rw [Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec]
  simp only [← Matrix.mulVec_mulVec,hx,Matrix.mulVec_zero,zero_add,sub_zero]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_UnitaryExtension
-- END Solutions.UnitaryExtension

-- BEGIN Solutions.GivensRotations
section p2mFlat_Solutions_GivensRotations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

/-- A complex plane rotation, with the determinant-one convention. -/
def complexPlaneMatrix (a b : ℂ) : Op Bool := fun i j =>
  match i,j with
  | false,false => a
  | false,true => b
  | true,false => -star b
  | true,true => star a

lemma complexPlaneMatrix_unitary (a b : ℂ) (h : star a*a+star b*b=1) :
    (complexPlaneMatrix a b)ᴴ*complexPlaneMatrix a b=1 := by
  ext i j
  cases i <;> cases j
  <;> simp only [complexPlaneMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_bool,star_neg,star_star,Matrix.one_apply,Bool.false_eq_true,
    Bool.true_eq_false,if_false,if_true,neg_mul,neg_neg]
  all_goals first | linear_combination h | ring

def complexPlaneUnitary (a b : ℂ) (h : star a*a+star b*b=1) :
    Matrix.unitaryGroup Bool ℂ :=
  ⟨complexPlaneMatrix a b,complexPlaneMatrix_unitary a b h,
    mul_eq_one_comm.mp (complexPlaneMatrix_unitary a b h)⟩

def pairRadius (z w : ℂ) : ℝ := Real.sqrt (Complex.normSq z+Complex.normSq w)

lemma pairRadius_nonneg (z w : ℂ) : 0≤pairRadius z w := Real.sqrt_nonneg _

lemma pairRadius_sq (z w : ℂ) :
    pairRadius z w^2=Complex.normSq z+Complex.normSq w :=
  Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg z) (Complex.normSq_nonneg w))

lemma pairRadius_eq_zero_iff (z w : ℂ) : pairRadius z w=0 ↔ z=0 ∧ w=0 := by
  rw [pairRadius,Real.sqrt_eq_zero (add_nonneg (Complex.normSq_nonneg z) (Complex.normSq_nonneg w)),
    add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg z) (Complex.normSq_nonneg w),
    Complex.normSq_eq_zero,Complex.normSq_eq_zero]

lemma givens_coefficients (z w : ℂ) (h : pairRadius z w≠0) :
    star (star z/(pairRadius z w:ℂ))*(star z/(pairRadius z w:ℂ))+
      star (star w/(pairRadius z w:ℂ))*(star w/(pairRadius z w:ℂ))=1 := by
  have hr : (pairRadius z w:ℂ)≠0 := by exact_mod_cast h
  have hs : (pairRadius z w:ℂ)^2=star z*z+star w*w := by
    change (pairRadius z w:ℂ)^2=starRingEnd ℂ z*z+starRingEnd ℂ w*w
    rw [← Complex.normSq_eq_conj_mul_self,← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast pairRadius_sq z w
  simp only [star_div₀,star_star,Complex.star_def,Complex.conj_ofReal,map_star,Complex.conj_conj]
  simp only [Complex.star_def] at hs
  field_simp
  linear_combination -hs

/-- This exact two-dimensional unitary eliminates the second coordinate. -/
def givensUnitary (z w : ℂ) : Matrix.unitaryGroup Bool ℂ :=
  if h : pairRadius z w=0 then 1
  else complexPlaneUnitary (star z/(pairRadius z w:ℂ))
    (star w/(pairRadius z w:ℂ)) (givens_coefficients z w h)

lemma givensUnitary_mulVec (z w : ℂ) :
    (givensUnitary z w : Op Bool)*ᵥ(fun i => if i then w else z)=
      (fun i => if i then 0 else (pairRadius z w:ℂ)) := by
  by_cases h : pairRadius z w=0
  · obtain ⟨rfl,rfl⟩ := (pairRadius_eq_zero_iff z w).mp h
    simp [givensUnitary,pairRadius]
  · have hr : (pairRadius z w:ℂ)≠0 := by exact_mod_cast h
    have hs : (pairRadius z w:ℂ)^2=star z*z+star w*w := by
      change (pairRadius z w:ℂ)^2=starRingEnd ℂ z*z+starRingEnd ℂ w*w
      rw [← Complex.normSq_eq_conj_mul_self,← Complex.normSq_eq_conj_mul_self]
      exact_mod_cast pairRadius_sq z w
    funext i
    cases i
    · simp only [givensUnitary,dif_neg h,complexPlaneUnitary,complexPlaneMatrix,
        Matrix.mulVec,dotProduct,Fintype.sum_bool,Bool.false_eq_true,if_false,if_true]
      field_simp
      linear_combination -hs
    · simp only [givensUnitary,dif_neg h,complexPlaneUnitary,complexPlaneMatrix,
        Matrix.mulVec,dotProduct,Fintype.sum_bool,Bool.false_eq_true,if_false,if_true,star_div₀,star_star,
        Complex.star_def,Complex.conj_ofReal,map_star,Complex.conj_conj]
      ring

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_GivensRotations
-- END Solutions.GivensRotations

-- BEGIN Solutions.TwoLevelMatrices
section p2mFlat_Solutions_TwoLevelMatrices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

variable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

lemma inclusionMatrix_conjTranspose_mulVec (e : a ↪ b) (v : b → ℂ) (i : a) :
    ((inclusionMatrix e)ᴴ*ᵥv) i = v (e i) := by
  simp [Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,inclusionMatrix]

lemma inclusionMatrix_mulVec_selected (e : a ↪ b) (v : a → ℂ) (i : a) :
    (inclusionMatrix e*ᵥv) (e i)=v i := by
  simp [Matrix.mulVec,dotProduct,inclusionMatrix,e.injective.eq_iff]

lemma inclusionMatrix_mulVec_unselected (e : a ↪ b) (v : a → ℂ) (i : b)
    (hi : ∀ j,e j≠i) : (inclusionMatrix e*ᵥv) i=0 := by
  simp [Matrix.mulVec,dotProduct,inclusionMatrix,fun j => Ne.symm (hi j)]

lemma unitaryExtension_mulVec_selected (e : a ↪ b) (U : Op a) (v : b → ℂ) (i : a) :
    (unitaryExtensionMatrix (inclusionMatrix e) U*ᵥv) (e i)=
      (U*ᵥ(fun j => v (e j))) i := by
  have hv : (inclusionMatrix e)ᴴ*ᵥv=(fun j => v (e j)) :=
    funext (inclusionMatrix_conjTranspose_mulVec e v)
  simp only [unitaryExtensionMatrix,Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec,hv,Pi.add_apply,Pi.sub_apply,inclusionMatrix_mulVec_selected]
  ring

lemma unitaryExtension_mulVec_unselected (e : a ↪ b) (U : Op a) (v : b → ℂ) (i : b)
    (hi : ∀ j,e j≠i) : (unitaryExtensionMatrix (inclusionMatrix e) U*ᵥv) i=v i := by
  simp only [unitaryExtensionMatrix,Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec,Pi.add_apply,Pi.sub_apply,inclusionMatrix_mulVec_unselected e _ i hi]
  ring

def pairEmbedding (i j : b) (hij : i≠j) : Bool ↪ b where
  toFun t := if t then j else i
  inj' x y h := by cases x <;> cases y <;> simp_all

/-- An elementary two-coordinate unitary, with the identity on the complement. -/
def twoLevelUnitary (i j : b) (hij : i≠j) (U : Matrix.unitaryGroup Bool ℂ) :
    Matrix.unitaryGroup b ℂ :=
  unitaryExtension (inclusionMatrix (pairEmbedding i j hij))
    (inclusionMatrix_isometry _) U

lemma twoLevelUnitary_mulVec_first (i j : b) (hij : i≠j)
    (U : Matrix.unitaryGroup Bool ℂ) (v : b → ℂ) :
    ((twoLevelUnitary i j hij U : Op b)*ᵥv) i=
      (U : Op Bool) false false*v i+(U : Op Bool) false true*v j := by
  have h := unitaryExtension_mulVec_selected (pairEmbedding i j hij) (U : Op Bool) v false
  simpa only [twoLevelUnitary,unitaryExtension,pairEmbedding,Function.Embedding.coeFn_mk,
    Bool.false_eq_true,if_false,if_true,Matrix.mulVec,dotProduct,Fintype.sum_bool,add_comm] using h

lemma twoLevelUnitary_mulVec_second (i j : b) (hij : i≠j)
    (U : Matrix.unitaryGroup Bool ℂ) (v : b → ℂ) :
    ((twoLevelUnitary i j hij U : Op b)*ᵥv) j=
      (U : Op Bool) true false*v i+(U : Op Bool) true true*v j := by
  have h := unitaryExtension_mulVec_selected (pairEmbedding i j hij) (U : Op Bool) v true
  simpa only [twoLevelUnitary,unitaryExtension,pairEmbedding,Function.Embedding.coeFn_mk,
    Bool.false_eq_true,if_false,if_true,Matrix.mulVec,dotProduct,Fintype.sum_bool,add_comm] using h

lemma twoLevelUnitary_mulVec_other (i j : b) (hij : i≠j)
    (U : Matrix.unitaryGroup Bool ℂ) (v : b → ℂ) (k : b) (hki : k≠i) (hkj : k≠j) :
    ((twoLevelUnitary i j hij U : Op b)*ᵥv) k=v k := by
  apply unitaryExtension_mulVec_unselected
  intro t
  cases t
  · simpa [pairEmbedding] using Ne.symm hki
  · simpa [pairEmbedding] using Ne.symm hkj

lemma twoLevelGivens_mulVec_first (i j : b) (hij : i≠j) (v : b → ℂ) :
    ((twoLevelUnitary i j hij (givensUnitary (v i) (v j)) : Op b)*ᵥv) i=
      (pairRadius (v i) (v j):ℂ) := by
  rw [twoLevelUnitary_mulVec_first]
  have h := congrFun (givensUnitary_mulVec (v i) (v j)) false
  simpa only [Matrix.mulVec,dotProduct,Fintype.sum_bool,Bool.false_eq_true,if_false,if_true,add_comm] using h

lemma twoLevelGivens_mulVec_second (i j : b) (hij : i≠j) (v : b → ℂ) :
    ((twoLevelUnitary i j hij (givensUnitary (v i) (v j)) : Op b)*ᵥv) j=0 := by
  rw [twoLevelUnitary_mulVec_second]
  have h := congrFun (givensUnitary_mulVec (v i) (v j)) true
  simpa only [Matrix.mulVec,dotProduct,Fintype.sum_bool,Bool.false_eq_true,if_false,if_true,add_comm] using h

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TwoLevelMatrices
-- END Solutions.TwoLevelMatrices

-- BEGIN Solutions.GateColumns
section p2mFlat_Solutions_GateColumns

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def basisColumn {a : Type} [DecidableEq a] (i : a) : a → ℂ :=
  fun j => if j=i then 1 else 0

lemma matrix_mulVec_basisColumn {a b : Type} [Fintype a] [DecidableEq a]
    (A : Matrix b a ℂ) (j : a) : A*ᵥbasisColumn j=(fun i => A i j) := by
  funext i
  simp [Matrix.mulVec,dotProduct,basisColumn]

lemma inclusionMatrix_mulVec_basisColumn {a b : Type} [Fintype a] [DecidableEq a]
    [DecidableEq b] (e : a ↪ b) (j : a) :
    inclusionMatrix e*ᵥbasisColumn j=basisColumn (e j) := by
  rw [matrix_mulVec_basisColumn]
  funext i
  simp [inclusionMatrix,basisColumn,eq_comm]

lemma eq_update_iff {w : ℕ} (x y : Bits w) (t : Fin w) (b : Bool) :
    x=Function.update y t b ↔ (∀ s,s≠t → x s=y s) ∧ x t=b := by
  constructor
  · rintro rfl
    exact ⟨fun s hs => Function.update_of_ne hs _ _,by simp⟩
  · rintro ⟨h,ht⟩
    funext s
    by_cases hs : s=t
    · subst s
      simpa [Function.update] using ht
    · simpa [Function.update,hs] using h s hs

/-- Column formula for a one-qubit gate, including its full surrounding register. -/
lemma gateMatrix_one_column {w : ℕ} (t : Fin w) (U : Matrix.unitaryGroup Bool ℂ) (y : Bits w) :
    gateMatrix (.one t U)*ᵥbasisColumn y=
      ∑ b : Bool,(U : Op Bool) b (y t) • basisColumn (Function.update y t b) := by
  rw [matrix_mulVec_basisColumn]
  funext x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,basisColumn,eq_update_iff,gateMatrix]
  cases hx : x t <;> simp [hx]

/-- Column formula for an allowed controlled one-qubit unitary. -/
lemma gateMatrix_controlled_column {w : ℕ} (c t : Fin w) (hct : c≠t)
    (U : Matrix.unitaryGroup Bool ℂ) (y : Bits w) :
    gateMatrix (.two c t hct (controlledUnitary U))*ᵥbasisColumn y=
      ∑ b : Bool,((if y c then (U : Op Bool) else 1) b (y t)) •
        basisColumn (Function.update y t b) := by
  rw [matrix_mulVec_basisColumn]
  funext x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,basisColumn,eq_update_iff]
  have hrest : (∀ s,s≠t → x s=y s) ↔
      (∀ s,s≠c → s≠t → x s=y s) ∧ x c=y c := by
    constructor
    · intro h
      exact ⟨fun s _ hs => h s hs,h c hct⟩
    · rintro ⟨h,hc⟩ s hst
      by_cases hsc : s=c
      · simpa only [hsc] using hc
      · exact h s hsc hst
  simp only [hrest,gateMatrix,controlledUnitary,controlledMatrix]
  by_cases h : ∀ s,s≠c → s≠t → x s=y s
  · simp only [ne_eq] at h
    by_cases hc : x c=y c
    · simp only [h,hc,if_true,true_and]
      rw [hc]
      cases hy : y c <;> cases hx : x t <;> simp [h,hy,hx,Matrix.one_apply]
    · simp [h,hc]
  · simp only [ne_eq] at h
    simp [h]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_GateColumns
-- END Solutions.GateColumns

-- BEGIN Solutions.ControlledWireIntertwiner
section p2mFlat_Solutions_ControlledWireIntertwiner

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Apply a target unitary when a classical predicate of the input is true. -/
def controlledWireMatrix {n : ℕ} (p : Bits n → Bool) (t : Fin n)
    (U : Matrix.unitaryGroup Bool ℂ) : Op (Bits n) := fun x y =>
  if ∀ s,s≠t → x s=y s then
    (if p y then (U : Op Bool) else (1 : Op Bool)) (x t) (y t) else 0

lemma controlledWireMatrix_column {n : ℕ} (p : Bits n → Bool) (t : Fin n)
    (U : Matrix.unitaryGroup Bool ℂ) (y : Bits n) :
    controlledWireMatrix p t U*ᵥbasisColumn y=
      ∑ b : Bool,((if p y then (U : Op Bool) else (1 : Op Bool)) b (y t)) •
        basisColumn (Function.update y t b) := by
  rw [matrix_mulVec_basisColumn]
  funext x
  simp only [controlledWireMatrix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,basisColumn,
    eq_update_iff]
  cases hp : p y <;> cases hx : x t <;> simp [hp,hx]

/-- If an encoding preserves a target bit update, a controlled elementary gate
on the encoded register implements the corresponding logical controlled gate. -/
lemma controlledWire_encoding_intertwines {n w : ℕ}
    (e : Bits n ↪ Bits w) (t : Fin n) (c t' : Fin w) (hct : c≠t')
    (p : Bits n → Bool) (U : Matrix.unitaryGroup Bool ℂ)
    (ht : ∀ y,e y t'=y t) (hc : ∀ y,e y c=p y)
    (hu : ∀ y b,e (Function.update y t b)=Function.update (e y) t' b) :
    gateMatrix (.two c t' hct (controlledUnitary U))*inclusionMatrix e=
      inclusionMatrix e*controlledWireMatrix p t U := by
  ext x y
  have hv : gateMatrix (.two c t' hct (controlledUnitary U))*ᵥ
      (inclusionMatrix e*ᵥbasisColumn y)=
      inclusionMatrix e*ᵥ(controlledWireMatrix p t U*ᵥbasisColumn y) := by
    rw [inclusionMatrix_mulVec_basisColumn,gateMatrix_controlled_column,
      controlledWireMatrix_column,Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul,inclusionMatrix_mulVec_basisColumn,ht,hc,hu]
  have hx := congrFun hv x
  simp only [matrix_mulVec_basisColumn] at hx
  simpa only [Matrix.mulVec,dotProduct,Matrix.mul_apply] using hx

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ControlledWireIntertwiner
-- END Solutions.ControlledWireIntertwiner

-- BEGIN Solutions.BooleanControlEncoding
section p2mFlat_Solutions_BooleanControlEncoding

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def booleanDataWire {n m : ℕ} (C : BoolCircuit n m) (t : Fin n) : Fin (n+C.size+m) :=
  ⟨t.val,by omega⟩

lemma booleanOracleState_data {n m : ℕ} (C : BoolCircuit n m) (x : Bits n) (y : Bits m) (t : Fin n) :
    booleanOracleState C x y (booleanDataWire C t)=x t := by
  simp [booleanOracleState,booleanDataWire,t.isLt]

def booleanControlInput {n m : ℕ} (C : BoolCircuit n m) : Bits n ↪ Bits (n+C.size+m) where
  toFun x := booleanOracleState C x (fun _ => false)
  inj' x y h := by
    funext t
    have ht := congrFun h (booleanDataWire C t)
    simpa only [booleanOracleState_data] using ht

def booleanControlComputed {n m : ℕ} (C : BoolCircuit n m) : Bits n ↪ Bits (n+C.size+m) where
  toFun x := booleanOracleState C x (C.eval x)
  inj' x y h := by
    funext t
    have ht := congrFun h (booleanDataWire C t)
    simpa only [booleanOracleState_data] using ht

lemma booleanOracleState_update {n m : ℕ} (C : BoolCircuit n m)
    (x : Bits n) (y : Bits m) (t : Fin n) (b : Bool) :
    booleanOracleState C (Function.update x t b) y=
      Function.update (booleanOracleState C x y) (booleanDataWire C t) b := by
  funext i
  by_cases hit : i=booleanDataWire C t
  · subst i
    simp [booleanOracleState_data]
  · rw [Function.update_of_ne hit]
    by_cases hin : i.val < n
    · have hnt : (⟨i.val,hin⟩ : Fin n)≠t := by
        intro he
        apply hit
        apply Fin.ext
        exact congrArg (fun z : Fin n => z.val) he
      simp only [booleanOracleState,dif_pos hin,Function.update_of_ne hnt]
    · simp only [booleanOracleState,dif_neg hin]

lemma basisPermutation_mul_inclusion {a b : Type} [Fintype b] [DecidableEq b]
    (p : b ≃ b) (e f : a ↪ b) (h : ∀ x,p (e x)=f x) :
    (basisPermutationUnitary p : Op b)*inclusionMatrix e=inclusionMatrix f := by
  rw [basisPermutation_mul_rect]
  ext i j
  simp only [Matrix.submatrix_apply,id_eq,inclusionMatrix,p.symm_apply_eq,h]
  split_ifs <;> rfl

lemma booleanControl_compute {n m : ℕ} (C : BoolCircuit n m) (hC : C.WellFormed) :
    (basisPermutationUnitary (evaluateReversibleProgram (booleanComputeProgram C hC)) :
      Op (Bits (n+C.size+m)))*inclusionMatrix (booleanControlInput C)=
      inclusionMatrix (booleanControlComputed C) := by
  apply basisPermutation_mul_inclusion
  intro x
  change evaluateReversibleProgram (booleanComputeProgram C hC)
    (booleanOracleState C x (fun _ => false))=booleanOracleState C x (C.eval x)
  rw [booleanComputeProgram_oracle]
  simp only [Bool.xor_false]

lemma booleanControl_wire_ne {n : ℕ} (C : BoolCircuit n 1) (t : Fin n) :
    booleanOutputTarget C 0≠booleanDataWire C t := by
  intro he
  have hv := congrArg (fun i : Fin (n+C.size+1) => i.val) he
  dsimp [booleanOutputTarget,booleanDataWire] at hv
  have ht := t.isLt
  omega

lemma booleanControl_gate_intertwines {n : ℕ} (C : BoolCircuit n 1) (t : Fin n)
    (U : Matrix.unitaryGroup Bool ℂ)
    (hC : ∀ x b,C.eval (Function.update x t b) 0=C.eval x 0) :
    gateMatrix (.two (booleanOutputTarget C 0) (booleanDataWire C t)
      (booleanControl_wire_ne C t) (controlledUnitary U))*inclusionMatrix (booleanControlComputed C)=
      inclusionMatrix (booleanControlComputed C)*controlledWireMatrix (fun x => C.eval x 0) t U := by
  apply controlledWire_encoding_intertwines
  · intro x
    exact booleanOracleState_data C x (C.eval x) t
  · intro x
    exact booleanOracleState_target C x (C.eval x) 0
  · intro x b
    change booleanOracleState C (Function.update x t b) (C.eval (Function.update x t b))=
      Function.update (booleanOracleState C x (C.eval x)) (booleanDataWire C t) b
    have he : C.eval (Function.update x t b)=C.eval x := by
      funext j
      have hj : j=(0 : Fin 1) := Subsingleton.elim _ _
      simpa only [hj] using hC x b
    rw [he,booleanOracleState_update]

lemma booleanControl_conjugation {n : ℕ} (C : BoolCircuit n 1) (hC : C.WellFormed)
    (t : Fin n) (U : Matrix.unitaryGroup Bool ℂ)
    (ht : ∀ x b,C.eval (Function.update x t b) 0=C.eval x 0) :
    let P : Op (Bits (n+C.size+1)) :=
      basisPermutationUnitary (evaluateReversibleProgram (booleanComputeProgram C hC))
    Pᴴ*gateMatrix (.two (booleanOutputTarget C 0) (booleanDataWire C t)
      (booleanControl_wire_ne C t) (controlledUnitary U))*P*inclusionMatrix (booleanControlInput C)=
      inclusionMatrix (booleanControlInput C)*controlledWireMatrix (fun x => C.eval x 0) t U := by
  dsimp only
  let P : Matrix.unitaryGroup (Bits (n+C.size+1)) ℂ :=
    basisPermutationUnitary (evaluateReversibleProgram (booleanComputeProgram C hC))
  have hP : (P : Op (Bits (n+C.size+1)))ᴴ*(P : Op (Bits (n+C.size+1)))=1 := P.property.1
  have hcompute := booleanControl_compute C hC
  change (P : Op (Bits (n+C.size+1)))*inclusionMatrix (booleanControlInput C)=
    inclusionMatrix (booleanControlComputed C) at hcompute
  rw [Matrix.mul_assoc,Matrix.mul_assoc,hcompute,
    booleanControl_gate_intertwines C t U ht,← Matrix.mul_assoc,← hcompute,
    ← Matrix.mul_assoc,hP,Matrix.one_mul]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_BooleanControlEncoding
-- END Solutions.BooleanControlEncoding

-- BEGIN Solutions.CleanCircuitSemantics
section p2mFlat_Solutions_CleanCircuitSemantics

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def fixedEnvironmentEmbedding {a b : ℕ} (C : Circuit a b) (e₀ : Environment C → Bool) :
    Bits b ↪ Bits C.wires where
  toFun z := (splitOutput C).symm (z,e₀)
  inj' z z' h := by
    have ht := congrArg (splitOutput C) h
    simpa using congrArg Prod.fst ht

/-- A circuit whose entire discarded register is fixed implements its coherent
output matrix on every input operator. -/
lemma circuitChannel_fixed_environment {a b : ℕ} (C : Circuit a b)
    (V : Matrix (Bits b) (Bits a) ℂ) (e₀ : Environment C → Bool)
    (hV : circuitUnitary C*inputEmbedding C=inclusionMatrix (fixedEnvironmentEmbedding C e₀)*V)
    (X : Op (Bits a)) : circuitChannel C X=V*X*Vᴴ := by
  have hK (e : Environment C → Bool) : circuitKraus C e=if e=e₀ then V else 0 := by
    ext z y
    rw [circuitKraus,Matrix.submatrix_apply,id_eq,hV]
    simp only [Matrix.mul_apply,inclusionMatrix,fixedEnvironmentEmbedding,
      Function.Embedding.coeFn_mk,Equiv.symm_apply_eq,Equiv.apply_symm_apply,Prod.mk.injEq,
      ite_mul,one_mul,zero_mul]
    by_cases he : e=e₀
    · simp [he]
    · simp [he]
  rw [circuitChannel_kraus]
  simp only [hK]
  rw [Finset.sum_eq_single e₀]
  · simp
  · intro e he hne
    simp only [if_neg hne,Matrix.zero_mul,Matrix.conjTranspose_zero]
  · simp

lemma prefix_output_pad_split {n : ℕ} (C : Circuit n n)
    (ho : ∀ i,(C.output i).val=i.val) (x : Bits n) :
    splitOutput C (padInput C x)=(x,fun _ => false) := by
  apply Prod.ext
  · funext i
    change padInput C x (C.output i)=x i
    have hi : (C.output i).val < n := by rw [ho];exact i.isLt
    simp only [padInput,dif_pos hi]
    congr 1
    exact Fin.ext (ho i)
  · funext i
    have hn : n ≤ i.val.val := by
      by_contra h
      have hi : i.val.val < n := by omega
      apply i.property ⟨i.val.val,hi⟩
      apply Fin.ext
      exact ho _
    change padInput C x i.val=false
    simp only [padInput,dif_neg (Nat.not_lt.mpr hn)]

lemma prefix_output_environment_embedding {n : ℕ} (C : Circuit n n)
    (ho : ∀ i,(C.output i).val=i.val) :
    inclusionMatrix (fixedEnvironmentEmbedding C (fun _ => false))=inputEmbedding C := by
  ext z x
  rw [inputEmbedding_eq]
  simp only [inclusionMatrix,fixedEnvironmentEmbedding,Function.Embedding.coeFn_mk]
  have he : (splitOutput C).symm (x,fun _ => false)=padInput C x := by
    apply (splitOutput C).injective
    rw [Equiv.apply_symm_apply,prefix_output_pad_split C ho]
  simp only [he]

lemma circuitChannel_clean_prefix {n : ℕ} (C : Circuit n n)
    (ho : ∀ i,(C.output i).val=i.val) (V : Op (Bits n))
    (hV : circuitUnitary C*inputEmbedding C=inputEmbedding C*V) (X : Op (Bits n)) :
    circuitChannel C X=V*X*Vᴴ := by
  apply circuitChannel_fixed_environment C V (fun _ => false)
  rw [prefix_output_environment_embedding C ho]
  exact hV

def prefixEmbedding (n s : ℕ) : Fin n ↪ Fin (n+s) where
  toFun i := i.castAdd s
  inj' i j h := Fin.ext (congrArg (fun z : Fin (n+s) => z.val) h)

abbrev cleanGateListCircuit (n s : ℕ) (gs : List (Gate (n+s))) : Circuit n n where
  wires := n+s
  input_fits := Nat.le_add_right n s
  output := prefixEmbedding n s
  gates := gs

lemma cleanGateListCircuit_pad_split (n s : ℕ) (gs : List (Gate (n+s))) (x : Bits n) :
    splitOutput (cleanGateListCircuit n s gs) (padInput (cleanGateListCircuit n s gs) x)=
      (x,fun _ => false) := by
  apply Prod.ext
  · funext i
    change padInput (cleanGateListCircuit n s gs) x (prefixEmbedding n s i)=x i
    simp [padInput,prefixEmbedding,i.isLt]
  · funext i
    have hn : n ≤ i.val.val := by
      by_contra h
      have hi : i.val.val < n := by omega
      apply i.property ⟨i.val.val,hi⟩
      apply Fin.ext
      rfl
    change padInput (cleanGateListCircuit n s gs) x i.val=false
    simp [padInput,Nat.not_lt.mpr hn]

lemma cleanGateListCircuit_environment_embedding (n s : ℕ) (gs : List (Gate (n+s))) :
    inclusionMatrix (fixedEnvironmentEmbedding (cleanGateListCircuit n s gs) (fun _ => false))=
      inputEmbedding (cleanGateListCircuit n s gs) := by
  ext z x
  rw [inputEmbedding_eq]
  simp only [inclusionMatrix,fixedEnvironmentEmbedding,Function.Embedding.coeFn_mk]
  have he : (splitOutput (cleanGateListCircuit n s gs)).symm (x,fun _ => false)=
      padInput (cleanGateListCircuit n s gs) x := by
    apply (splitOutput (cleanGateListCircuit n s gs)).injective
    rw [Equiv.apply_symm_apply,cleanGateListCircuit_pad_split]
  simp only [he]

lemma cleanGateListCircuit_channel (n s : ℕ) (gs : List (Gate (n+s)))
    (V : Op (Bits n))
    (hV : circuitUnitary (cleanGateListCircuit n s gs)*inputEmbedding (cleanGateListCircuit n s gs)=
      inputEmbedding (cleanGateListCircuit n s gs)*V) (X : Op (Bits n)) :
    circuitChannel (cleanGateListCircuit n s gs) X=V*X*Vᴴ := by
  apply circuitChannel_fixed_environment _ V (fun _ => false)
  rw [cleanGateListCircuit_environment_embedding]
  exact hV

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_CleanCircuitSemantics
-- END Solutions.CleanCircuitSemantics

-- BEGIN Solutions.BooleanControlledCircuit
section p2mFlat_Solutions_BooleanControlledCircuit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def booleanControlledGates {n : ℕ} (C : BoolCircuit n 1) (hC : C.WellFormed)
    (t : Fin n) (U : Matrix.unitaryGroup Bool ℂ) : List (Gate (n+C.size+1)) :=
  (booleanComputeProgram C hC).flatMap compileReversibleOp ++
    [.two (booleanOutputTarget C 0) (booleanDataWire C t)
      (booleanControl_wire_ne C t) (controlledUnitary U)] ++
    (booleanComputeProgram C hC).reverse.flatMap compileReversibleOp

def booleanControlledCircuit {n : ℕ} (C : BoolCircuit n 1) (hC : C.WellFormed)
    (t : Fin n) (U : Matrix.unitaryGroup Bool ℂ) : Circuit n n where
  wires := n+C.size+1
  input_fits := by omega
  output := ⟨booleanDataWire C,fun i j h => Fin.ext (congrArg (fun k : Fin (n+C.size+1) => k.val) h)⟩
  gates := booleanControlledGates C hC t U

lemma booleanControlledCircuit_size {n : ℕ} (C : BoolCircuit n 1) (hC : C.WellFormed)
    (t : Fin n) (U : Matrix.unitaryGroup Bool ℂ) :
    circuitSize (booleanControlledCircuit C hC t U) ≤ n+61*C.size+12 := by
  have hp := booleanComputeProgram_length C hC
  have hf := compileReversibleProgram_length (booleanComputeProgram C hC)
  have hb := compileReversibleProgram_length (booleanComputeProgram C hC).reverse
  simp only [List.length_reverse] at hb
  change n+C.size+1+(booleanControlledGates C hC t U).length ≤ _
  simp only [booleanControlledGates,List.length_append,List.length_cons,List.length_nil]
  omega

lemma booleanControlledCircuit_unitary {n : ℕ} (C : BoolCircuit n 1) (hC : C.WellFormed)
    (t : Fin n) (U : Matrix.unitaryGroup Bool ℂ) :
    let P : Op (Bits (n+C.size+1)) :=
      basisPermutationUnitary (evaluateReversibleProgram (booleanComputeProgram C hC))
    circuitUnitary (booleanControlledCircuit C hC t U)=
      Pᴴ*gateMatrix (.two (booleanOutputTarget C 0) (booleanDataWire C t)
        (booleanControl_wire_ne C t) (controlledUnitary U))*P := by
  dsimp only
  change (booleanControlledGates C hC t U).foldl (fun A g => gateMatrix g*A) 1=_
  have hf : ((booleanComputeProgram C hC).flatMap compileReversibleOp).foldl
      (fun A g => gateMatrix g*A) 1=
      (basisPermutationUnitary (evaluateReversibleProgram (booleanComputeProgram C hC)) :
        Op (Bits (n+C.size+1))) := compileReversibleProgram_unitary _
  have hb : ((booleanComputeProgram C hC).reverse.flatMap compileReversibleOp).foldl
      (fun A g => gateMatrix g*A) 1=
      (basisPermutationUnitary (evaluateReversibleProgram (booleanComputeProgram C hC)).symm :
        Op (Bits (n+C.size+1))) := by
    have h := compileReversibleProgram_unitary (booleanComputeProgram C hC).reverse
    change _=(basisPermutationUnitary
      (evaluateReversibleProgram (booleanComputeProgram C hC).reverse) : Op (Bits (n+C.size+1))) at h
    rw [evaluateReversibleProgram_reverse] at h
    exact h
  unfold booleanControlledGates
  rw [List.foldl_append,List.foldl_append,foldl_gateMatrix_mul,hb]
  simp only [List.foldl_cons,List.foldl_nil]
  rw [hf,← basisPermutation_conjTranspose]
  simp only [Matrix.mul_assoc]

lemma booleanControlledCircuit_pad {n : ℕ} (C : BoolCircuit n 1) (hC : C.WellFormed)
    (t : Fin n) (U : Matrix.unitaryGroup Bool ℂ) (x : Bits n) :
    padInput (booleanControlledCircuit C hC t U) x=booleanControlInput C x := by
  funext i
  change (if h : i.val < n then x ⟨i.val,h⟩ else false)=booleanOracleState C x (fun _ => false) i
  dsimp only [booleanOracleState]
  split_ifs <;> simp_all

lemma booleanControlledCircuit_input {n : ℕ} (C : BoolCircuit n 1) (hC : C.WellFormed)
    (t : Fin n) (U : Matrix.unitaryGroup Bool ℂ) :
    inputEmbedding (booleanControlledCircuit C hC t U)=inclusionMatrix (booleanControlInput C) := by
  ext z x
  rw [inputEmbedding_eq,booleanControlledCircuit_pad]
  simp only [inclusionMatrix]
  split_ifs <;> simp_all

/-- A Boolean circuit controlling a target-independent predicate gives a clean
quantum conditional unitary with a linear overhead in its Boolean gate count. -/
lemma booleanControlledCircuit_channel {n : ℕ} (C : BoolCircuit n 1) (hC : C.WellFormed)
    (t : Fin n) (U : Matrix.unitaryGroup Bool ℂ)
    (ht : ∀ x b,C.eval (Function.update x t b) 0=C.eval x 0) (X : Op (Bits n)) :
    circuitChannel (booleanControlledCircuit C hC t U) X=
      controlledWireMatrix (fun x => C.eval x 0) t U*X*
        (controlledWireMatrix (fun x => C.eval x 0) t U)ᴴ := by
  apply circuitChannel_clean_prefix _ (fun _ => rfl)
  rw [booleanControlledCircuit_input,booleanControlledCircuit_unitary]
  exact booleanControl_conjugation C hC t U ht

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_BooleanControlledCircuit
-- END Solutions.BooleanControlledCircuit

-- BEGIN Solutions.BooleanComparators
section p2mFlat_Solutions_BooleanComparators

set_option autoImplicit false
noncomputable section
open QAlgorithms
namespace RandomDimReduction.Channel.BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] bool_false bool_true

def binaryValue : {q : ℕ} → (Fin q → Bool) → ℕ
  | 0,_ => 0
  | q+1,x => (if x (Fin.last q) then 2^q else 0)+binaryValue (fun i => x i.castSucc)

def binaryLess : {q : ℕ} → (Fin q → Bool) → (Fin q → Bool) → Bool
  | 0,_,_ => false
  | q+1,x,y => ((!x (Fin.last q)) && y (Fin.last q)) ||
      ((!(Bool.xor (x (Fin.last q)) (y (Fin.last q)))) &&
        binaryLess (fun i => x i.castSucc) (fun i => y i.castSucc))

lemma binaryValue_lt {q : ℕ} (x : Fin q → Bool) : binaryValue x < 2^q := by
  induction q with
  | zero => simp [binaryValue]
  | succ q ih =>
    have hb := ih (fun i => x i.castSucc)
    simp only [binaryValue,pow_succ]
    cases x (Fin.last q) <;> dsimp <;> omega

lemma binaryLess_correct {q : ℕ} (x y : Fin q → Bool) :
    binaryLess x y=true ↔ binaryValue x < binaryValue y := by
  induction q with
  | zero => simp [binaryLess,binaryValue]
  | succ q ih =>
    have hx := binaryValue_lt (fun i => x i.castSucc)
    have hy := binaryValue_lt (fun i => y i.castSucc)
    have hh := ih (fun i => x i.castSucc) (fun i => y i.castSucc)
    change (((!x (Fin.last q)) && y (Fin.last q)) ||
      ((!(Bool.xor (x (Fin.last q)) (y (Fin.last q)))) &&
        binaryLess (fun i => x i.castSucc) (fun i => y i.castSucc)))=true ↔
      (if x (Fin.last q) then 2^q else 0)+binaryValue (fun i => x i.castSucc) <
        (if y (Fin.last q) then 2^q else 0)+binaryValue (fun i => y i.castSucc)
    cases ha : x (Fin.last q) <;> cases hb : y (Fin.last q) <;>
      simp [ha,hb,hh] <;> omega

lemma hp_binaryLess {ι : Type} (i₀ : ι) {q : ℕ} (a b : Fin q → ι) :
    HasProgram (fun x (_ : Unit) => binaryLess (fun j => x (a j)) (fun j => x (b j))) (11*q+3) := by
  induction q with
  | zero => simpa [binaryLess] using hp_const i₀ false
  | succ q ih =>
    have hlo := ih (fun i => a i.castSucc) (fun i => b i.castSucc)
    have hna := hp_neg (hp_wire (fun _ : Unit => a (Fin.last q)))
    have hhi := hp_mul hna (hp_wire (fun _ : Unit => b (Fin.last q)))
    have heq := hp_neg (hp_xor_wires (a (Fin.last q)) (b (Fin.last q)))
    have hsame := hp_mul heq hlo
    have hor := hp_scalar_op hhi hsame .or
    apply hp_mono (a:=((0+1)+0+1)+((4+1)+(11*q+3)+1)+1) _ (by omega)
    convert hor using 1
    funext x u
    rfl

lemma binaryValue_testBit {q : ℕ} (x : Fin q → Bool) (i : Fin q) :
    Nat.testBit (binaryValue x) i.val=x i := by
  induction q with
  | zero => exact i.elim0
  | succ q ih =>
    by_cases hi : i.val=q
    · have he : i=Fin.last q := Fin.ext hi
      subst i
      change Nat.testBit ((if x (Fin.last q) then 2^q else 0)+binaryValue (fun j => x j.castSucc)) q=x (Fin.last q)
      have hb := Nat.testBit_eq_false_of_lt (binaryValue_lt (fun j => x j.castSucc))
      cases hx : x (Fin.last q) <;> simp [hx,Nat.testBit_two_pow_add_eq,hb]
    · have hiq : i.val < q := by have := i.isLt;omega
      let j : Fin q := ⟨i.val,hiq⟩
      have he : j.castSucc=i := Fin.ext rfl
      have hh := ih (fun k => x k.castSucc) j
      simp only [he] at hh
      change Nat.testBit ((if x (Fin.last q) then 2^q else 0)+binaryValue (fun j => x j.castSucc)) i.val=x i
      cases hx : x (Fin.last q)
      · simpa only [if_neg Bool.false_ne_true,Nat.zero_add] using hh
      · simpa [Nat.testBit_two_pow_add_gt hiq] using hh

lemma binaryValue_natBits {q a : ℕ} (ha : a < 2^q) :
    binaryValue (fun i : Fin q => Nat.testBit a i.val)=a := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < q
  · exact binaryValue_testBit _ ⟨j,hj⟩
  · have hp : 2^q ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt ((binaryValue_lt _).trans_le hp),Nat.testBit_eq_false_of_lt (ha.trans_le hp)]

lemma binaryLess_natBits {q a b : ℕ} (ha : a < 2^q) (hb : b < 2^q) :
    binaryLess (fun i : Fin q => Nat.testBit a i.val) (fun i : Fin q => Nat.testBit b i.val)=true ↔ a < b := by
  rw [binaryLess_correct,binaryValue_natBits ha,binaryValue_natBits hb]

end RandomDimReduction.Channel.BooleanPrograms
end
end p2mFlat_Solutions_BooleanComparators
-- END Solutions.BooleanComparators

-- BEGIN Solutions.BooleanEquality
section p2mFlat_Solutions_BooleanEquality

set_option autoImplicit false
noncomputable section
open QAlgorithms
open scoped BigOperators
namespace RandomDimReduction.Channel.BooleanPrograms
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] bool_false bool_true

lemma bool_mul_eq_true (a b : Bool) : a*b=true ↔ a=true ∧ b=true := by
  cases a <;> cases b <;> decide

lemma bool_prod_eq_true {ι : Type} (s : Finset ι) (f : ι → Bool) :
    ∏ i ∈ s,f i = true ↔ ∀ i ∈ s,f i=true := by
  induction s using Finset.induction_on with
  | empty => simp [← bool_true]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi,bool_mul_eq_true,ih,Finset.forall_mem_insert]

lemma bool_not_xor_true (a b : Bool) : Bool.not (Bool.xor a b)=true ↔ a=b := by
  cases a <;> cases b <;> decide

def bitsEqual {q : ℕ} (x y : Fin q → Bool) : Bool := ∏ i,!(Bool.xor (x i) (y i))

lemma bitsEqual_correct {q : ℕ} (x y : Fin q → Bool) : bitsEqual x y=true ↔ x=y := by
  rw [bitsEqual,bool_prod_eq_true]
  constructor
  · intro h
    funext i
    exact (bool_not_xor_true (x i) (y i)).mp (h i (Finset.mem_univ _))
  · intro h i hi
    exact (bool_not_xor_true (x i) (y i)).mpr (congrFun h i)

lemma binaryValue_injective (q : ℕ) : Function.Injective (@binaryValue q) := by
  intro x y h
  funext i
  rw [← binaryValue_testBit x i,← binaryValue_testBit y i,h]

lemma bitsEqual_value {q : ℕ} (x y : Fin q → Bool) :
    bitsEqual x y=true ↔ binaryValue x=binaryValue y := by
  rw [bitsEqual_correct,(binaryValue_injective q).eq_iff]

lemma hp_bitsEqual {ι : Type} (i₀ : ι) {q : ℕ} (a b : Fin q → ι) :
    HasProgram (fun x (_ : Unit) => bitsEqual (fun j => x (a j)) (fun j => x (b j))) (6*q+3) := by
  have h := hp_prod i₀ (fun x j => !(Bool.xor (x (a j)) (x (b j))))
    (fun j => hp_neg (hp_xor_wires (a j) (b j)))
  convert h using 1
  · funext x u
    congr 1
  · ring

end RandomDimReduction.Channel.BooleanPrograms
end
end p2mFlat_Solutions_BooleanEquality
-- END Solutions.BooleanEquality

-- BEGIN Solutions.ZeroControlledCircuit
section p2mFlat_Solutions_ZeroControlledCircuit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open QAlgorithms Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise BigOperators
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

def zeroExcept {n : ℕ} (t : Fin n) (x : Bits n) : Bool :=
  ∏ j,if j=t then true else !(x j)

lemma zeroExcept_update {n : ℕ} (t : Fin n) (x : Bits n) (b : Bool) :
    zeroExcept t (Function.update x t b)=zeroExcept t x := by
  apply Finset.prod_congr rfl
  intro j hj
  by_cases h : j=t
  · simp [h]
  · simp only [if_neg h,Function.update_of_ne h]

lemma zeroExcept_correct {n : ℕ} (t : Fin n) (x : Bits n) :
    zeroExcept t x=true ↔ ∀ j,j≠t → x j=false := by
  rw [zeroExcept,BooleanPrograms.bool_prod_eq_true]
  constructor
  · intro h j hj
    have he := h j (Finset.mem_univ _)
    simp only [if_neg hj] at he
    cases hx : x j <;> simp_all
  · intro h j hj
    by_cases he : j=t
    · simp [he]
    · simp only [if_neg he,h j he,Bool.not_false]

lemma zeroExcept_hasProgram {n : ℕ} (t : Fin n) :
    BooleanPrograms.HasProgram (fun x (_ : Fin 1) => zeroExcept t x) (4*n+3) := by
  open BooleanPrograms in
  have h (j : Fin n) : HasProgram (fun x (_ : Unit) => if j=t then true else !(x j)) 3 := by
    by_cases hj : j=t
    · simpa [hj] using hp_const t true
    · simpa only [if_neg hj,Function.comp_apply] using hp_mono (hp_neg (hp_wire (fun _ : Unit => j))) (by decide : 1 ≤ 3)
  have H := BooleanPrograms.hp_prod t (fun x j => if j=t then true else !(x j)) h
  have H' := BooleanPrograms.hp_map H (fun _ : Fin 1 => ())
  convert H' using 1 <;> first | rfl | omega

lemma exists_zeroControlledCircuit {n : ℕ} (t : Fin n) (U : Matrix.unitaryGroup Bool ℂ) :
    ∃ C : Circuit n n,circuitSize C ≤ 245*n+195 ∧
      (∀ i,(C.output i).val=i.val) ∧
      (circuitUnitary C*inputEmbedding C=inputEmbedding C*controlledWireMatrix (zeroExcept t) t U) ∧
      ∀ X : Op (Bits n),circuitChannel C X=
        controlledWireMatrix (zeroExcept t) t U*X*(controlledWireMatrix (zeroExcept t) t U)ᴴ := by
  obtain ⟨B,hB,hlen,hval⟩ := BooleanPrograms.program_circuit (zeroExcept_hasProgram t)
  refine ⟨booleanControlledCircuit B hB t U,?_,fun _ => rfl,?_,?_⟩
  · have hs := booleanControlledCircuit_size B hB t U
    omega
  · rw [booleanControlledCircuit_unitary,booleanControlledCircuit_input]
    have h := booleanControl_conjugation B hB t U (by
      intro x b
      simp only [hval]
      exact zeroExcept_update t x b)
    simp only [hval] at h
    exact h
  · intro X
    have h := booleanControlledCircuit_channel B hB t U (by
      intro x b
      simp only [hval]
      exact zeroExcept_update t x b) X
    simpa only [hval] using h

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ZeroControlledCircuit
-- END Solutions.ZeroControlledCircuit

-- BEGIN Solutions.TwoLevelElimination
section p2mFlat_Solutions_TwoLevelElimination

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

variable (a : Type) [Fintype a] [DecidableEq a]

structure TwoLevelFactor where
  first : a
  second : a
  distinct : first≠second
  block : Matrix.unitaryGroup Bool ℂ

variable {a}

def TwoLevelFactor.value (f : TwoLevelFactor a) : Matrix.unitaryGroup a ℂ :=
  twoLevelUnitary f.first f.second f.distinct f.block

def twoLevelProduct (fs : List (TwoLevelFactor a)) : Matrix.unitaryGroup a ℂ :=
  (fs.map TwoLevelFactor.value).prod

def TwoLevelFactor.Supported (f : TwoLevelFactor a) (s : Finset a) : Prop :=
  f.first∈s ∧ f.second∈s

lemma twoLevelProduct_nil : (twoLevelProduct ([] : List (TwoLevelFactor a)) : Op a)=1 := rfl

lemma twoLevelProduct_cons (f : TwoLevelFactor a) (fs : List (TwoLevelFactor a)) :
    (twoLevelProduct (f::fs) : Op a)=(f.value : Op a)*(twoLevelProduct fs : Op a) := rfl

lemma twoLevelProduct_append (fs gs : List (TwoLevelFactor a)) :
    (twoLevelProduct (fs++gs) : Op a)=(twoLevelProduct fs : Op a)*(twoLevelProduct gs : Op a) := by
  simp only [twoLevelProduct,List.map_append,List.prod_append]
  rfl

lemma TwoLevelFactor.fixes_zero (f : TwoLevelFactor a) (v : a → ℂ)
    (hi : v f.first=0) (hj : v f.second=0) : (f.value : Op a)*ᵥv=v := by
  funext k
  by_cases hki : k=f.first
  · subst k
    rw [TwoLevelFactor.value,twoLevelUnitary_mulVec_first,hi,hj]
    simp
  · by_cases hkj : k=f.second
    · subst k
      rw [TwoLevelFactor.value,twoLevelUnitary_mulVec_second,hi,hj]
      simp
    · exact twoLevelUnitary_mulVec_other _ _ _ _ _ _ hki hkj

lemma twoLevelProduct_fixes_zero (s : Finset a) (fs : List (TwoLevelFactor a))
    (hfs : ∀ f∈fs,f.Supported s) (v : a → ℂ) (hv : ∀ j∈s,v j=0) :
    (twoLevelProduct fs : Op a)*ᵥv=v := by
  induction fs with
  | nil => simp only [twoLevelProduct_nil,Matrix.one_mulVec]
  | cons f fs ih =>
    rw [twoLevelProduct_cons,← Matrix.mulVec_mulVec,ih (fun g hg => hfs g (by simp [hg]))]
    exact f.fixes_zero v (hv _ (hfs f (by simp)).1) (hv _ (hfs f (by simp)).2)

lemma twoLevelProduct_unselected (s : Finset a) (fs : List (TwoLevelFactor a))
    (hfs : ∀ f∈fs,f.Supported s) (v : a → ℂ) (j : a) (hj : j∉s) :
    ((twoLevelProduct fs : Op a)*ᵥv) j=v j := by
  induction fs with
  | nil => simp only [twoLevelProduct_nil,Matrix.one_mulVec]
  | cons f fs ih =>
    rw [twoLevelProduct_cons,← Matrix.mulVec_mulVec,
      show f.value=twoLevelUnitary f.first f.second f.distinct f.block from rfl,
      twoLevelUnitary_mulVec_other]
    · exact ih (fun g hg => hfs g (by simp [hg]))
    · intro he
      exact hj (he ▸ (hfs f (by simp)).1)
    · intro he
      exact hj (he ▸ (hfs f (by simp)).2)

/-- Eliminate a prescribed finite set of vector coordinates with at most one
plane rotation per coordinate, keeping every untouched coordinate unchanged. -/
lemma exists_twoLevel_elimination (i : a) (s : Finset a) (hi : i∉s) (v : a → ℂ) :
    ∃ fs : List (TwoLevelFactor a), fs.length ≤ s.card ∧
      (∀ f∈fs,f.Supported (insert i s)) ∧
      ∀ j∈s,((twoLevelProduct fs : Op a)*ᵥv) j=0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp,by simp⟩
  | @insert j s hjs ih =>
    have his : i∉s := fun h => hi (Finset.mem_insert_of_mem h)
    have hij : i≠j := fun h => hi (by simp [h])
    obtain ⟨fs,hlen,hsupp,hzero⟩ := ih his
    let w := (twoLevelProduct fs : Op a)*ᵥv
    let f : TwoLevelFactor a := ⟨i,j,hij,givensUnitary (w i) (w j)⟩
    refine ⟨f::fs,?_,?_,?_⟩
    · simp only [List.length_cons,Finset.card_insert_of_notMem hjs]
      omega
    · intro g hg
      simp only [List.mem_cons] at hg
      rcases hg with rfl|hg
      · exact ⟨by simp [f],by simp [f]⟩
      · obtain ⟨h1,h2⟩ := hsupp g hg
        exact ⟨Finset.mem_insert.mpr (Finset.mem_insert.mp h1 |>.elim Or.inl
          (fun h => Or.inr (Finset.mem_insert_of_mem h))),
          Finset.mem_insert.mpr (Finset.mem_insert.mp h2 |>.elim Or.inl
          (fun h => Or.inr (Finset.mem_insert_of_mem h)))⟩
    · intro k hk
      rw [twoLevelProduct_cons,← Matrix.mulVec_mulVec]
      change ((twoLevelUnitary i j hij (givensUnitary (w i) (w j)) : Op a)*ᵥw) k=0
      rcases Finset.mem_insert.mp hk with hkj|hks
      · subst k
        exact twoLevelGivens_mulVec_second i j hij w
      · rw [twoLevelUnitary_mulVec_other i j hij _ w k]
        · exact hzero k hks
        · intro he
          exact his (he ▸ hks)
        · intro he
          exact hjs (he ▸ hks)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TwoLevelElimination
-- END Solutions.TwoLevelElimination

-- BEGIN Solutions.ZeroControlledTwoLevel
section p2mFlat_Solutions_ZeroControlledTwoLevel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise BigOperators
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma sum_basisColumn {a : Type} [Fintype a] [DecidableEq a] (v : a → ℂ) :
    ∑ i,v i • basisColumn i=v := by
  funext j
  simp [basisColumn]

lemma twoLevelUnitary_column {a : Type} [Fintype a] [DecidableEq a]
    (i j : a) (hij : i≠j) (U : Matrix.unitaryGroup Bool ℂ) (c : Bool) :
    (twoLevelUnitary i j hij U : Op a)*ᵥbasisColumn (pairEmbedding i j hij c)=
      ∑ b : Bool,(U : Op Bool) b c • basisColumn (pairEmbedding i j hij b) := by
  let E := inclusionMatrix (pairEmbedding i j hij)
  have hE : (twoLevelUnitary i j hij U : Op a)*E=E*(U : Op Bool) :=
    unitaryExtension_intertwines E (inclusionMatrix_isometry _) U
  rw [← inclusionMatrix_mulVec_basisColumn (pairEmbedding i j hij) c,
    Matrix.mulVec_mulVec,hE,← Matrix.mulVec_mulVec,matrix_mulVec_basisColumn]
  rw [← sum_basisColumn (fun b => (U : Op Bool) b c),Matrix.mulVec_sum]
  simp only [E,Matrix.mulVec_smul,inclusionMatrix_mulVec_basisColumn]

def singleBit {n : ℕ} (t : Fin n) : Bits n := Function.update (fun _ => false) t true

lemma zero_ne_singleBit {n : ℕ} (t : Fin n) : (fun _ : Fin n => false)≠singleBit t := by
  intro he
  have h := congrFun he t
  simp [singleBit] at h

lemma zeroExcept_update_canonical {n : ℕ} (t : Fin n) (x : Bits n)
    (hx : zeroExcept t x=true) (b : Bool) :
    Function.update x t b=pairEmbedding (fun _ => false) (singleBit t) (zero_ne_singleBit t) b := by
  have hz := (zeroExcept_correct t x).mp hx
  funext j
  by_cases hj : j=t
  · subst j
    cases b <;> simp [pairEmbedding,singleBit]
  · cases b <;> simp [pairEmbedding,singleBit,Function.update_of_ne hj,hz j hj]

lemma controlledWireMatrix_column_false {n : ℕ} (p : Bits n → Bool) (t : Fin n)
    (U : Matrix.unitaryGroup Bool ℂ) (x : Bits n) (hx : p x=false) :
    controlledWireMatrix p t U*ᵥbasisColumn x=basisColumn x := by
  rw [controlledWireMatrix_column,hx]
  simp only [Bool.false_eq_true,if_false,Matrix.one_apply]
  simp only [ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [Function.update_eq_self]

lemma zeroControlledWire_eq_twoLevel {n : ℕ} (t : Fin n) (U : Matrix.unitaryGroup Bool ℂ) :
    controlledWireMatrix (zeroExcept t) t U=
      (twoLevelUnitary (fun _ => false) (singleBit t) (zero_ne_singleBit t) U : Op (Bits n)) := by
  ext z x
  have hv : controlledWireMatrix (zeroExcept t) t U*ᵥbasisColumn x=
      (twoLevelUnitary (fun _ => false) (singleBit t) (zero_ne_singleBit t) U : Op (Bits n))*ᵥ
        basisColumn x := by
    cases hx : zeroExcept t x
    · rw [controlledWireMatrix_column_false _ _ _ _ hx]
      symm
      apply TwoLevelFactor.fixes_zero
        (⟨fun _ => false,singleBit t,zero_ne_singleBit t,U⟩ : TwoLevelFactor (Bits n))
      · simp only [basisColumn]
        have he : (fun _ : Fin n => false)≠x := by
          intro he
          subst x
          have hzero : zeroExcept t (fun _ : Fin n => false)=true :=
            (zeroExcept_correct _ _).mpr (fun _ _ => rfl)
          rw [hzero] at hx
          contradiction
        exact if_neg he
      · simp only [basisColumn]
        have he : singleBit t≠x := by
          intro he
          subst x
          have hzero : zeroExcept t (singleBit t)=true := by
            apply (zeroExcept_correct _ _).mpr
            intro j hj
            simp [singleBit,Function.update_of_ne hj]
          rw [hzero] at hx
          contradiction
        exact if_neg he
    · have he : x=pairEmbedding (fun _ => false) (singleBit t) (zero_ne_singleBit t) (x t) := by
        rw [← zeroExcept_update_canonical t x hx (x t),Function.update_eq_self]
      rw [controlledWireMatrix_column,hx]
      simp only [if_true]
      have H := twoLevelUnitary_column (fun _ : Fin n => false) (singleBit t)
        (zero_ne_singleBit t) U (x t)
      rw [← he] at H
      rw [H]
      apply Finset.sum_congr rfl
      intro b hb
      rw [zeroExcept_update_canonical t x hx b]
  have h := congrFun hv z
  simpa only [matrix_mulVec_basisColumn] using h

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ZeroControlledTwoLevel
-- END Solutions.ZeroControlledTwoLevel

-- BEGIN Solutions.AffinePairPrograms
section p2mFlat_Solutions_AffinePairPrograms

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

lemma exists_maskNotProgram {n : ℕ} (s : Finset (Fin n)) :
    ∃ ops : List (ReversibleOp n),ops.length ≤ s.card ∧
      ∀ (x : Bits n) i,evaluateReversibleProgram ops x i=if i∈s then !(x i) else x i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp,by intro x i;simp [evaluateReversibleProgram]⟩
  | @insert j s hjs ih =>
    obtain ⟨ops,hlen,heval⟩ := ih
    refine ⟨.bitNot j::ops,?_,?_⟩
    · simp only [List.length_cons,Finset.card_insert_of_notMem hjs]
      omega
    · intro x i
      rw [evaluateReversibleProgram_cons,Equiv.trans_apply,heval]
      change (if i∈s then !(notWireEquiv j x i) else notWireEquiv j x i)=_
      by_cases hij : i=j
      · subst i
        simp [hjs,notWireEquiv]
      · simp [hij,notWireEquiv,Function.update_of_ne hij]

lemma exists_fanoutProgram {n : ℕ} (t : Fin n) (s : Finset (Fin n)) (ht : t∉s) :
    ∃ ops : List (ReversibleOp n),ops.length ≤ s.card ∧
      ∀ (x : Bits n) i,evaluateReversibleProgram ops x i=
        if i∈s then Bool.xor (x t) (x i) else x i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp,by intro x i;simp [evaluateReversibleProgram]⟩
  | @insert j s hjs ih =>
    have htj : t≠j := fun he => ht (by simp [he])
    have hts : t∉s := fun h => ht (Finset.mem_insert_of_mem h)
    obtain ⟨ops,hlen,heval⟩ := ih hts
    refine ⟨.bitXor t j htj::ops,?_,?_⟩
    · simp only [List.length_cons,Finset.card_insert_of_notMem hjs]
      omega
    · intro x i
      rw [evaluateReversibleProgram_cons,Equiv.trans_apply,heval]
      change (if i∈s then Bool.xor (xorWireEquiv t j htj x t) (xorWireEquiv t j htj x i)
        else xorWireEquiv t j htj x i)=_
      by_cases hij : i=j
      · subst i
        simp [hjs,xorWireEquiv,htj]
      · simp [hij,xorWireEquiv,Function.update_of_ne hij,Function.update_of_ne htj]

/-- Hardcoded NOT/CNOT preprocessing maps any selected pair of distinct basis
words to the zero word and a single-bit word, using at most twice the width. -/
lemma exists_affinePairProgram {n : ℕ} (x y : Bits n) (hxy : x≠y) :
    ∃ (t : Fin n) (ops : List (ReversibleOp n)),ops.length ≤ 2*n ∧
      evaluateReversibleProgram ops x=(fun _ => false) ∧
      evaluateReversibleProgram ops y=singleBit t := by
  obtain ⟨t,ht⟩ : ∃ t,x t≠y t := by
    by_contra h
    push_neg at h
    exact hxy (funext h)
  let s : Finset (Fin n) := Finset.univ.filter (fun j => x j=true)
  let d : Bits n := fun j => Bool.xor (x j) (y j)
  let r : Finset (Fin n) := Finset.univ.filter (fun j => j≠t ∧ d j=true)
  have htr : t∉r := by simp [r]
  obtain ⟨ps,hplen,hp⟩ := exists_maskNotProgram s
  obtain ⟨qs,hqlen,hq⟩ := exists_fanoutProgram t r htr
  have hs : s.card ≤ n := by
    simpa using Finset.card_le_card (Finset.subset_univ s)
  have hr : r.card ≤ n := by
    simpa using Finset.card_le_card (Finset.subset_univ r)
  have hpx : evaluateReversibleProgram ps x=(fun _ => false) := by
    funext j
    rw [hp]
    cases hx : x j <;> simp [s,hx]
  have hpy : evaluateReversibleProgram ps y=d := by
    funext j
    rw [hp]
    cases hx : x j <;> cases hy : y j <;> simp [s,d,hx,hy]
  have hdt : d t=true := by
    dsimp only [d]
    cases hx : x t <;> cases hy : y t <;> simp_all
  refine ⟨t,ps++qs,by simp only [List.length_append];omega,?_,?_⟩
  · rw [evaluateReversibleProgram_append,Equiv.trans_apply,hpx]
    funext j
    rw [hq]
    split_ifs <;> rfl
  · rw [evaluateReversibleProgram_append,Equiv.trans_apply,hpy]
    funext j
    rw [hq]
    by_cases hjt : j=t
    · subst j
      simp [htr,hdt,singleBit]
    · cases hdj : d j <;> simp [r,hjt,hdj,hdt,singleBit,Function.update_of_ne hjt]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_AffinePairPrograms
-- END Solutions.AffinePairPrograms

-- BEGIN Solutions.TwoLevelConjugation
section p2mFlat_Solutions_TwoLevelConjugation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma unitaryExtension_intertwining {a b : Type} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (P : Matrix.unitaryGroup b ℂ)
    (E F : Matrix b a ℂ) (U : Op a) (hPE : (P : Op b)*E=F) :
    (P : Op b)*unitaryExtensionMatrix E U=unitaryExtensionMatrix F U*(P : Op b) := by
  have hP : (P : Op b)ᴴ*(P : Op b)=1 := P.property.1
  have hFP : Fᴴ*(P : Op b)=Eᴴ := by
    rw [← hPE,Matrix.conjTranspose_mul,Matrix.mul_assoc,hP,Matrix.mul_one]
  unfold unitaryExtensionMatrix
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul]
  congr 1
  · calc
      (P : Op b)*(E*U*Eᴴ)=((P : Op b)*E)*U*Eᴴ := by simp only [Matrix.mul_assoc]
      _ = F*U*(Fᴴ*(P : Op b)) := by rw [hPE,hFP]
      _ = (F*U*Fᴴ)*(P : Op b) := by simp only [Matrix.mul_assoc]
  · congr 1
    calc
      (P : Op b)*(E*Eᴴ)=((P : Op b)*E)*Eᴴ := by rw [Matrix.mul_assoc]
      _ = F*(Fᴴ*(P : Op b)) := by rw [hPE,hFP]
      _ = (F*Fᴴ)*(P : Op b) := by rw [Matrix.mul_assoc]

lemma twoLevel_basisPermutation_intertwines {a : Type} [Fintype a] [DecidableEq a]
    (p : a ≃ a) (i j : a) (hij : i≠j) (U : Matrix.unitaryGroup Bool ℂ) :
    (basisPermutationUnitary p : Op a)*(twoLevelUnitary i j hij U : Op a)=
      (twoLevelUnitary (p i) (p j) (fun h => hij (p.injective h)) U : Op a)*
        (basisPermutationUnitary p : Op a) := by
  apply unitaryExtension_intertwining
  apply basisPermutation_mul_inclusion
  intro c
  cases c <;> rfl

lemma twoLevel_basisPermutation_conjugation {a : Type} [Fintype a] [DecidableEq a]
    (p : a ≃ a) (i j : a) (hij : i≠j) (U : Matrix.unitaryGroup Bool ℂ) :
    (basisPermutationUnitary p : Op a)ᴴ*
      (twoLevelUnitary (p i) (p j) (fun h => hij (p.injective h)) U : Op a)*
        (basisPermutationUnitary p : Op a)=(twoLevelUnitary i j hij U : Op a) := by
  rw [Matrix.mul_assoc,← twoLevel_basisPermutation_intertwines,← Matrix.mul_assoc]
  have hp : (basisPermutationUnitary p : Op a)ᴴ*(basisPermutationUnitary p : Op a)=1 :=
    (basisPermutationUnitary p).property.1
  rw [hp,Matrix.one_mul]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TwoLevelConjugation
-- END Solutions.TwoLevelConjugation

-- BEGIN Solutions.LiftWireIsometries
section p2mFlat_Solutions_LiftWireIsometries

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def attachBits {v w : ℕ} (e : Fin v ↪ Fin w) (e₀ : Unselected e → Bool) : Bits v ↪ Bits w where
  toFun x := (splitSelected e).symm (x,e₀)
  inj' x y h := by
    have ht := congrArg (splitSelected e) h
    simpa using congrArg Prod.fst ht

lemma splitSelected_attachBits {v w : ℕ} (e : Fin v ↪ Fin w)
    (e₀ : Unselected e → Bool) (x : Bits v) :
    splitSelected e (attachBits e e₀ x)=(x,e₀) := Equiv.apply_symm_apply _ _

lemma matrix_mul_inclusion {a b c : Type} [Fintype b] [DecidableEq b]
    (A : Matrix a b ℂ) (e : c ↪ b) : A*inclusionMatrix e=A.submatrix id e := by
  ext i j
  simp [Matrix.mul_apply,inclusionMatrix,Matrix.submatrix_apply]

lemma inclusion_mul_inclusion {a b c : Type} [Fintype b] [DecidableEq b] [DecidableEq a]
    (e : b ↪ a) (f : c ↪ b) : inclusionMatrix e*inclusionMatrix f=inclusionMatrix (f.trans e) := by
  rw [matrix_mul_inclusion]
  rfl

/-- A lifted wire operator preserves any fixed state of the unselected wires. -/
lemma liftWireMatrix_attach_intertwines {v w : ℕ} (e : Fin v ↪ Fin w)
    (e₀ : Unselected e → Bool) (A : Op (Bits v)) :
    liftWireMatrix e A*inclusionMatrix (attachBits e e₀)=inclusionMatrix (attachBits e e₀)*A := by
  ext x y
  rw [matrix_mul_inclusion]
  simp only [Matrix.submatrix_apply,id_eq,liftWireMatrix_apply]
  have hs := splitSelected_attachBits e e₀ y
  have hsel : (fun i => attachBits e e₀ y (e i))=y := congrArg Prod.fst hs
  have henv : (fun i : Unselected e => attachBits e e₀ y i.val)=e₀ := congrArg Prod.snd hs
  rw [hsel,henv]
  have he (z : Bits v) : x=attachBits e e₀ z ↔
      (fun i => x (e i))=z ∧ (fun i : Unselected e => x i.val)=e₀ := by
    rw [← (splitSelected e).injective.eq_iff,splitSelected_attachBits,Prod.mk.injEq]
    rfl
  simp only [Matrix.mul_apply,inclusionMatrix,he,ite_mul,one_mul,zero_mul]
  by_cases hx : (fun i : Unselected e => x i.val)=e₀
  · simp only [hx,and_true,if_true]
    simp
  · simp only [hx,and_false,if_false,Finset.sum_const_zero]

lemma liftWireMatrix_input_intertwines {n b c : ℕ} (C : Circuit n b) (D : Circuit n c)
    (e : Fin C.wires ↪ Fin D.wires) (e₀ : Unselected e → Bool)
    (hs : ∀ x,splitSelected e (padInput D x)=(padInput C x,e₀))
    (A : Op (Bits C.wires)) (V : Op (Bits n)) (hA : A*inputEmbedding C=inputEmbedding C*V) :
    liftWireMatrix e A*inputEmbedding D=inputEmbedding D*V := by
  let J := inclusionMatrix (attachBits e e₀)
  have hE : J*inputEmbedding C=inputEmbedding D := by
    let f : Bits n ↪ Bits C.wires := ⟨padInput C,padInput_injective C⟩
    have hf : inputEmbedding C=inclusionMatrix f := by
      ext x y
      rw [inputEmbedding_eq]
      simp only [inclusionMatrix,f,Function.Embedding.coeFn_mk]
      split_ifs <;> simp_all
    rw [hf,inclusion_mul_inclusion]
    ext z x
    rw [inputEmbedding_eq]
    have he : attachBits e e₀ (padInput C x)=padInput D x := by
      apply (splitSelected e).injective
      rw [splitSelected_attachBits,hs]
    simp only [inclusionMatrix,Function.Embedding.trans_apply,Function.Embedding.coeFn_mk,f,he]
  rw [← hE,← Matrix.mul_assoc,liftWireMatrix_attach_intertwines,Matrix.mul_assoc,hA,
    ← Matrix.mul_assoc,hE]

lemma splitSelected_padInput {n b c : ℕ} (C : Circuit n b) (D : Circuit n c)
    (e : Fin C.wires ↪ Fin D.wires)
    (he : ∀ i : Fin n,e ⟨i.val,lt_of_lt_of_le i.isLt C.input_fits⟩=
      ⟨i.val,lt_of_lt_of_le i.isLt D.input_fits⟩) (x : Bits n) :
    splitSelected e (padInput D x)=(padInput C x,fun _ => false) := by
  apply Prod.ext
  · funext j
    change padInput D x (e j)=padInput C x j
    by_cases hj : j.val < n
    · let i : Fin n := ⟨j.val,hj⟩
      have hj' : j=(⟨i.val,lt_of_lt_of_le i.isLt C.input_fits⟩ : Fin C.wires) := Fin.ext rfl
      rw [hj',he]
      simp only [padInput,dif_pos i.isLt]
    · have hei : ¬(e j).val < n := by
        intro hi
        let i : Fin n := ⟨(e j).val,hi⟩
        have hji : j=(⟨i.val,lt_of_lt_of_le i.isLt C.input_fits⟩ : Fin C.wires) := by
          apply e.injective
          rw [he]
        have hv := congrArg (fun k : Fin C.wires => k.val) hji
        exact hj (hv ▸ i.isLt)
      simp only [padInput,dif_neg hei,dif_neg hj]
  · funext j
    change padInput D x j.val=false
    have hj : ¬j.val.val < n := by
      intro hi
      let i : Fin n := ⟨j.val.val,hi⟩
      apply j.property ⟨i.val,lt_of_lt_of_le i.isLt C.input_fits⟩
      rw [he]
    simp only [padInput,dif_neg hj]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_LiftWireIsometries
-- END Solutions.LiftWireIsometries

-- BEGIN Solutions.CleanCircuitComposition
section p2mFlat_Solutions_CleanCircuitComposition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma composeCircuit_prefix_output {n : ℕ} (C D : Circuit n n)
    (hC : ∀ i,(C.output i).val=i.val) (hD : ∀ i,(D.output i).val=i.val) :
    ∀ i,((composeCircuit C D).output i).val=i.val := by
  intro i
  have he : D.output i=(⟨i.val,lt_of_lt_of_le i.isLt D.input_fits⟩ : Fin D.wires) := Fin.ext (hD i)
  change (secondCircuitWire C D (D.output i)).val=i.val
  rw [he,secondCircuitWire_input]
  exact hC i

/-- Composition preserves a clean ancillary register and composes the coherent
logical operators, with the actual counted circuit construction. -/
lemma composeCircuit_clean_intertwines {n : ℕ} (C D : Circuit n n)
    (hC : ∀ i,(C.output i).val=i.val) (U V : Op (Bits n))
    (hU : circuitUnitary C*inputEmbedding C=inputEmbedding C*U)
    (hV : circuitUnitary D*inputEmbedding D=inputEmbedding D*V) :
    circuitUnitary (composeCircuit C D)*inputEmbedding (composeCircuit C D)=
      inputEmbedding (composeCircuit C D)*(V*U) := by
  let E : Matrix (Bits (C.wires+D.wires)) (Bits n) ℂ := inputEmbedding (composeCircuit C D)
  have hfirst : liftWireMatrix (firstCircuitWire C D) (circuitUnitary C)*
      E=E*U := by
    apply liftWireMatrix_input_intertwines C (composeCircuit C D) (firstCircuitWire C D)
      (fun _ => false) _ _ _ hU
    exact splitSelected_padInput C (composeCircuit C D) (firstCircuitWire C D) (fun i => rfl)
  have hsecond : liftWireMatrix (secondCircuitWire C D) (circuitUnitary D)*
      E=E*V := by
    apply liftWireMatrix_input_intertwines D (composeCircuit C D) (secondCircuitWire C D)
      (fun _ => false) _ _ _ hV
    apply splitSelected_padInput
    intro i
    apply Fin.ext
    have hv := congrArg (fun j : Fin (C.wires+D.wires) => j.val) (secondCircuitWire_input C D i)
    exact hv.trans (hC i)
  let A : Op (Bits (C.wires+D.wires)) := circuitUnitary (composeCircuit C D)
  have hA : A=liftWireMatrix (secondCircuitWire C D) (circuitUnitary D)*
      liftWireMatrix (firstCircuitWire C D) (circuitUnitary C) := composeCircuit_unitary C D
  change A*E=E*(V*U)
  rw [hA,Matrix.mul_assoc,hfirst,← Matrix.mul_assoc,hsecond,Matrix.mul_assoc]

lemma composeCircuit_clean_channel {n : ℕ} (C D : Circuit n n)
    (hC : ∀ i,(C.output i).val=i.val) (hD : ∀ i,(D.output i).val=i.val) (U V : Op (Bits n))
    (hU : circuitUnitary C*inputEmbedding C=inputEmbedding C*U)
    (hV : circuitUnitary D*inputEmbedding D=inputEmbedding D*V) (X : Op (Bits n)) :
    circuitChannel (composeCircuit C D) X=(V*U)*X*(V*U)ᴴ := by
  apply circuitChannel_clean_prefix _ (composeCircuit_prefix_output C D hC hD)
  exact composeCircuit_clean_intertwines C D hC U V hU hV

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_CleanCircuitComposition
-- END Solutions.CleanCircuitComposition

-- BEGIN Solutions.TwoLevelCircuitSynthesis
section p2mFlat_Solutions_TwoLevelCircuitSynthesis

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma reversibleProgramCircuit_input {n : ℕ} (ops : List (ReversibleOp n)) :
    inputEmbedding (reversibleProgramCircuit ops)=(1 : Op (Bits n)) :=
  gateListCircuit_input _

lemma reversibleProgramCircuit_clean {n : ℕ} (ops : List (ReversibleOp n)) :
    circuitUnitary (reversibleProgramCircuit ops)*inputEmbedding (reversibleProgramCircuit ops)=
      inputEmbedding (reversibleProgramCircuit ops)*
        (basisPermutationUnitary (evaluateReversibleProgram ops) : Op (Bits n)) := by
  rw [reversibleProgramCircuit_input,Matrix.mul_one,Matrix.one_mul,reversibleProgramCircuit_unitary]
  rfl

/-- Any two-coordinate unitary on computational basis words has an exact clean
implementation with a number of elementary gates and wires linear in width. -/
lemma exists_twoLevelCircuit {n : ℕ} (x y : Bits n) (hxy : x≠y)
    (U : Matrix.unitaryGroup Bool ℂ) :
    ∃ C : Circuit n n,circuitSize C ≤ 267*n+195 ∧
      (∀ i,(C.output i).val=i.val) ∧
      (circuitUnitary C*inputEmbedding C=inputEmbedding C*(twoLevelUnitary x y hxy U : Op (Bits n))) ∧
      ∀ X : Op (Bits n),circuitChannel C X=
        (twoLevelUnitary x y hxy U : Op (Bits n))*X*(twoLevelUnitary x y hxy U : Op (Bits n))ᴴ := by
  obtain ⟨t,ops,hlen,hx,hy⟩ := exists_affinePairProgram x y hxy
  obtain ⟨Cz,hsizez,houtz,hcleanz,hchannelz⟩ := exists_zeroControlledCircuit t U
  let Cp := reversibleProgramCircuit ops
  let Cq := reversibleProgramCircuit ops.reverse
  let p := evaluateReversibleProgram ops
  let P : Op (Bits n) := basisPermutationUnitary p
  let T : Op (Bits n) := twoLevelUnitary x y hxy U
  let Z : Op (Bits n) := controlledWireMatrix (zeroExcept t) t U
  have hp : circuitUnitary Cp*inputEmbedding Cp=inputEmbedding Cp*P := reversibleProgramCircuit_clean ops
  have hq : circuitUnitary Cq*inputEmbedding Cq=inputEmbedding Cq*Pᴴ := by
    have h := reversibleProgramCircuit_clean ops.reverse
    rw [evaluateReversibleProgram_reverse,← basisPermutation_conjTranspose] at h
    exact h
  have htarget : Pᴴ*(Z*P)=T := by
    dsimp only [P,Z,T]
    rw [zeroControlledWire_eq_twoLevel,← Matrix.mul_assoc]
    have h := twoLevel_basisPermutation_conjugation p x y hxy U
    have hpx : p x=(fun _ => false) := hx
    have hpy : p y=singleBit t := hy
    simpa only [hpx,hpy] using h
  have hfirst := composeCircuit_clean_intertwines Cp Cz (fun _ => rfl) P Z hp hcleanz
  have houtfirst := composeCircuit_prefix_output Cp Cz (fun _ => rfl) houtz
  let C := composeCircuit (composeCircuit Cp Cz) Cq
  have hout : ∀ i,(C.output i).val=i.val :=
    composeCircuit_prefix_output _ Cq houtfirst (fun _ => rfl)
  have hclean : circuitUnitary C*inputEmbedding C=inputEmbedding C*T := by
    have h := composeCircuit_clean_intertwines (composeCircuit Cp Cz) Cq houtfirst (Z*P) Pᴴ hfirst hq
    simpa only [htarget] using h
  refine ⟨C,?_,hout,hclean,?_⟩
  · have hpSize := reversibleProgramCircuit_size ops
    have hqSize := reversibleProgramCircuit_size ops.reverse
    simp only [List.length_reverse] at hqSize
    change circuitSize (composeCircuit (composeCircuit Cp Cz) Cq) ≤ _
    rw [composeCircuit_size,composeCircuit_size]
    dsimp only [Cp,Cq] at *
    omega
  · intro X
    exact circuitChannel_clean_prefix C hout T hclean X

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TwoLevelCircuitSynthesis
-- END Solutions.TwoLevelCircuitSynthesis

-- BEGIN Solutions.TriangularUnitary
section p2mFlat_Solutions_TriangularUnitary

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma upperTriangular_unitary_diagonal {a : Type} [Fintype a] [DecidableEq a] [LinearOrder a]
    (U : Matrix.unitaryGroup a ℂ) (hU : (U : Op a).IsUpperTriangular) :
    (U : Op a)=Matrix.diagonal (fun i => (U : Op a) i i) := by
  have hleft : (U : Op a)ᴴ*(U : Op a)=1 := U.property.1
  letI : Invertible (U : Op a) := ⟨(U : Op a)ᴴ,hleft,U.property.2⟩
  have hinv : (U : Op a)⁻¹=(U : Op a)ᴴ := Matrix.inv_eq_left_inv hleft
  have hT := Matrix.blockTriangular_inv_of_blockTriangular hU
  rw [hinv] at hT
  ext i j
  by_cases hij : i=j
  · subst j
    simp
  · rw [Matrix.diagonal_apply_ne _ hij]
    rcases lt_or_gt_of_ne hij with hij|hji
    · have hz := hT hij
      change star ((U : Op a) i j)=0 at hz
      exact star_eq_zero.mp hz
    · exact hU hji

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TriangularUnitary
-- END Solutions.TriangularUnitary

-- BEGIN Solutions.UnitaryTriangularization
section p2mFlat_Solutions_UnitaryTriangularization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma exists_twoLevel_partial_triangularization {n : ℕ} (A : Op (Fin n)) (m : ℕ) (hm : m ≤ n) :
    ∃ fs : List (TwoLevelFactor (Fin n)), fs.length ≤ n*m ∧
      ∀ (j i : Fin n),j.val < m → j < i →
        ((twoLevelProduct fs : Op (Fin n))*A) i j=0 := by
  induction m with
  | zero =>
    refine ⟨[],by simp,?_⟩
    intro j i hj
    omega
  | succ m ih =>
    obtain ⟨fs,hlen,hzero⟩ := ih (by omega)
    let p : Fin n := ⟨m,by omega⟩
    let s : Finset (Fin n) := Finset.univ.filter (fun j => p < j)
    let B : Op (Fin n) := (twoLevelProduct fs : Op (Fin n))*A
    have hp : p∉s := by simp [s]
    obtain ⟨gs,hglen,hgsupp,hgzero⟩ := exists_twoLevel_elimination p s hp (fun i => B i p)
    refine ⟨gs++fs,?_,?_⟩
    · have hs : s.card ≤ n := by
        simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_le_card (Finset.subset_univ s)
      rw [List.length_append,Nat.mul_succ]
      omega
    · intro j i hj hji
      rw [twoLevelProduct_append,Matrix.mul_assoc]
      change ((twoLevelProduct gs : Op (Fin n))*B) i j=0
      change ((twoLevelProduct gs : Op (Fin n))*ᵥ(fun k => B k j)) i=0
      by_cases hjm : j.val < m
      · have hw : ∀ k∈insert p s,B k j=0 := by
          intro k hk
          apply hzero j k hjm
          rcases Finset.mem_insert.mp hk with rfl|hks
          · exact hjm
          · have hpk := (Finset.mem_filter.mp hks).2
            exact lt_trans (show j < p from hjm) hpk
        rw [twoLevelProduct_fixes_zero (insert p s) gs hgsupp _ hw]
        exact hzero j i hjm hji
      · have hjp : j=p := by apply Fin.ext;dsimp only [p];omega
        subst j
        exact hgzero i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hji⟩)

/-- QR elimination of an arbitrary complex matrix needs at most quadratically
many two-coordinate rotations. -/
lemma exists_twoLevel_triangularization {n : ℕ} (A : Op (Fin n)) :
    ∃ fs : List (TwoLevelFactor (Fin n)), fs.length ≤ n^2 ∧
      ((twoLevelProduct fs : Op (Fin n))*A).IsUpperTriangular := by
  obtain ⟨fs,hlen,hzero⟩ := exists_twoLevel_partial_triangularization A n le_rfl
  refine ⟨fs,by simpa only [pow_two] using hlen,?_⟩
  intro i j hji
  exact hzero j i j.isLt hji

/-- Multiplying a unitary by quadratically many plane rotations leaves only
one diagonal phase per basis vector. -/
lemma exists_twoLevel_diagonalization {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ (fs : List (TwoLevelFactor (Fin n))) (d : Fin n → ℂ),
      fs.length ≤ n^2 ∧ (∀ i,star (d i)*d i=1) ∧
      (twoLevelProduct fs : Op (Fin n))*(U : Op (Fin n))=Matrix.diagonal d := by
  obtain ⟨fs,hlen,htri⟩ := exists_twoLevel_triangularization (U : Op (Fin n))
  let V : Matrix.unitaryGroup (Fin n) ℂ := twoLevelProduct fs*U
  have hd : (V : Op (Fin n))=Matrix.diagonal (fun i => (V : Op (Fin n)) i i) :=
    upperTriangular_unitary_diagonal V htri
  refine ⟨fs,fun i => (V : Op (Fin n)) i i,hlen,?_,hd⟩
  intro i
  have hv : (V : Op (Fin n))ᴴ*(V : Op (Fin n))=1 := V.property.1
  rw [hd,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal] at hv
  have hi := congrArg (fun M : Op (Fin n) => M i i) hv
  simpa using hi

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_UnitaryTriangularization
-- END Solutions.UnitaryTriangularization

-- BEGIN Solutions.UnitaryPhaseFactors
section p2mFlat_Solutions_UnitaryPhaseFactors

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def phaseUnitary (z : ℂ) (hz : star z*z=1) : Matrix.unitaryGroup Bool ℂ := by
  have hz' : (starRingEnd ℂ) z*z=1 := hz
  let A : Op Bool := Matrix.diagonal (fun b => if b then 1 else z)
  have hA : Aᴴ*A=1 := by
    dsimp only [A]
    rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    ext b c
    cases b <;> cases c <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hz']
  exact ⟨A,hA,mul_eq_one_comm.mp hA⟩

lemma twoLevel_phase {a : Type} [Fintype a] [DecidableEq a]
    (i j : a) (hij : i≠j) (z : ℂ) (hz : star z*z=1) :
    (twoLevelUnitary i j hij (phaseUnitary z hz) : Op a)=
      Matrix.diagonal (fun k => if k=i then z else 1) := by
  ext k l
  calc
    _ = ((twoLevelUnitary i j hij (phaseUnitary z hz) : Op a)*ᵥbasisColumn l) k := by
      rw [matrix_mulVec_basisColumn]
    _ = _ := by
      by_cases hki : k=i
      · subst k
        rw [twoLevelUnitary_mulVec_first]
        simp only [phaseUnitary,Matrix.diagonal_apply,basisColumn,Bool.false_eq_true,
          if_false,if_true,mul_zero,zero_mul,add_zero,Matrix.diagonal_apply_eq]
        split_ifs <;> simp_all
      · by_cases hkj : k=j
        · subst k
          rw [twoLevelUnitary_mulVec_second]
          simp only [phaseUnitary,Matrix.diagonal_apply,basisColumn,Bool.true_eq_false,
            if_false,if_true,zero_mul,one_mul,zero_add]
          split_ifs <;> simp_all
        · rw [twoLevelUnitary_mulVec_other _ _ _ _ _ _ hki hkj]
          simp only [basisColumn,Matrix.diagonal_apply]
          split_ifs <;> simp_all

lemma exists_diagonal_twoLevel_factors {a : Type} [Fintype a] [DecidableEq a]
    (mate : a → a) (hmate : ∀ i,i≠mate i) (d : a → ℂ) (hd : ∀ i,star (d i)*d i=1)
    (s : Finset a) :
    ∃ fs : List (TwoLevelFactor a),fs.length ≤ s.card ∧
      (twoLevelProduct fs : Op a)=Matrix.diagonal (fun k => if k∈s then d k else 1) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨[],by simp,?_⟩
    simp only [twoLevelProduct_nil,Finset.notMem_empty,if_false]
    exact Matrix.diagonal_one.symm
  | @insert i s his ih =>
    obtain ⟨fs,hlen,hfs⟩ := ih
    let f : TwoLevelFactor a := ⟨i,mate i,hmate i,phaseUnitary (d i) (hd i)⟩
    refine ⟨f::fs,?_,?_⟩
    · simp only [List.length_cons,Finset.card_insert_of_notMem his]
      omega
    · rw [twoLevelProduct_cons,hfs]
      change (twoLevelUnitary i (mate i) (hmate i) (phaseUnitary (d i) (hd i)) : Op a)*_=_
      rw [twoLevel_phase,Matrix.diagonal_mul_diagonal]
      apply congrArg Matrix.diagonal
      funext k
      by_cases hk : k=i
      · subst k
        simp [his]
      · simp [hk]

def TwoLevelFactor.adjoint {a : Type} [Fintype a] [DecidableEq a] (f : TwoLevelFactor a) :
    TwoLevelFactor a := ⟨f.first,f.second,f.distinct,star f.block⟩

lemma unitaryExtensionMatrix_conjTranspose {a b : Type} [Fintype a] [Fintype b]
    [DecidableEq b] (E : Matrix b a ℂ) (U : Op a) :
    (unitaryExtensionMatrix E U)ᴴ=unitaryExtensionMatrix E Uᴴ := by
  simp only [unitaryExtensionMatrix,Matrix.conjTranspose_add,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_one,
    Matrix.mul_assoc]

lemma TwoLevelFactor.adjoint_value {a : Type} [Fintype a] [DecidableEq a] (f : TwoLevelFactor a) :
    (f.adjoint.value : Op a)=(f.value : Op a)ᴴ := by
  change unitaryExtensionMatrix _ (f.block : Op Bool)ᴴ=(unitaryExtensionMatrix _ (f.block : Op Bool))ᴴ
  exact (unitaryExtensionMatrix_conjTranspose _ _).symm

lemma twoLevelProduct_reverse_adjoint {a : Type} [Fintype a] [DecidableEq a]
    (fs : List (TwoLevelFactor a)) :
    (twoLevelProduct (fs.reverse.map TwoLevelFactor.adjoint) : Op a)=(twoLevelProduct fs : Op a)ᴴ := by
  induction fs with
  | nil => simp only [List.reverse_nil,List.map_nil,twoLevelProduct_nil,Matrix.conjTranspose_one]
  | cons f fs ih =>
    rw [List.reverse_cons,List.map_append,twoLevelProduct_append,ih,twoLevelProduct_cons,
      Matrix.conjTranspose_mul]
    simp only [List.map_cons,List.map_nil,twoLevelProduct_cons,twoLevelProduct_nil,Matrix.mul_one,
      TwoLevelFactor.adjoint_value]

/-- Every finite-dimensional unitary in dimension at least two is a product of
at most N²+N two-coordinate unitary matrices. -/
lemma exists_twoLevel_factorization {n : ℕ} (mate : Fin n → Fin n)
    (hmate : ∀ i,i≠mate i) (U : Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ fs : List (TwoLevelFactor (Fin n)),fs.length ≤ n^2+n ∧
      (twoLevelProduct fs : Op (Fin n))=(U : Op (Fin n)) := by
  obtain ⟨gs,d,hlen,hd,hdiag⟩ := exists_twoLevel_diagonalization U
  obtain ⟨hs,hhs,hphase⟩ := exists_diagonal_twoLevel_factors mate hmate d hd Finset.univ
  have hphase' : (twoLevelProduct hs : Op (Fin n))=Matrix.diagonal d := by simpa using hphase
  refine ⟨gs.reverse.map TwoLevelFactor.adjoint++hs,?_,?_⟩
  · simp only [List.length_append,List.length_map,List.length_reverse] 
    simp only [Finset.card_univ,Fintype.card_fin] at hhs
    omega
  · rw [twoLevelProduct_append,twoLevelProduct_reverse_adjoint,hphase',← hdiag,← Matrix.mul_assoc]
    have hP : (twoLevelProduct gs : Op (Fin n))ᴴ*(twoLevelProduct gs : Op (Fin n))=1 :=
      (twoLevelProduct gs).property.1
    rw [hP,Matrix.one_mul]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_UnitaryPhaseFactors
-- END Solutions.UnitaryPhaseFactors

-- BEGIN Solutions.TwoLevelReindex
section p2mFlat_Solutions_TwoLevelReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma reindex_unitaryExtensionMatrix {a b c : Type} [Fintype a] [Fintype b] [Fintype c]
    [DecidableEq b] [DecidableEq c] (e : b ≃ c) (E : Matrix b a ℂ) (U : Op a) :
    Matrix.reindex e e (unitaryExtensionMatrix E U)=
      unitaryExtensionMatrix (Matrix.reindex e (Equiv.refl a) E) U := by
  have hAdd (A B : Op b) : Matrix.reindex e e (A+B)=Matrix.reindex e e A+Matrix.reindex e e B := rfl
  have hSub (A B : Op b) : Matrix.reindex e e (A-B)=Matrix.reindex e e A-Matrix.reindex e e B := rfl
  have hEU : Matrix.reindex e (Equiv.refl a) (E*U)=
      Matrix.reindex e (Equiv.refl a) E*U := by
    simpa only [Matrix.reindex_refl_refl] using (reindex_mul e (Equiv.refl a) (Equiv.refl a) E U).symm
  have h1 : Matrix.reindex e e (E*U*Eᴴ)=
      Matrix.reindex e (Equiv.refl a) E*U*(Matrix.reindex e (Equiv.refl a) E)ᴴ := by
    rw [Matrix.conjTranspose_reindex,← hEU,reindex_mul]
  have h2 : Matrix.reindex e e (E*Eᴴ)=
      Matrix.reindex e (Equiv.refl a) E*(Matrix.reindex e (Equiv.refl a) E)ᴴ := by
    rw [Matrix.conjTranspose_reindex,reindex_mul]
  unfold unitaryExtensionMatrix
  rw [hAdd,hSub,reindex_one,h1,h2]

def TwoLevelFactor.reindex {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (e : a ≃ b) (f : TwoLevelFactor a) : TwoLevelFactor b :=
  ⟨e f.first,e f.second,fun h => f.distinct (e.injective h),f.block⟩

lemma reindex_pair_inclusion {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (e : a ≃ b) (i j : a) (hij : i≠j) :
    Matrix.reindex e (Equiv.refl Bool) (inclusionMatrix (pairEmbedding i j hij))=
      inclusionMatrix (pairEmbedding (e i) (e j) (fun h => hij (e.injective h))) := by
  ext x c
  cases c <;> simp [Matrix.reindex_apply,inclusionMatrix,pairEmbedding,e.symm_apply_eq]

lemma TwoLevelFactor.reindex_value {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (e : a ≃ b) (f : TwoLevelFactor a) :
    ((TwoLevelFactor.reindex e f).value : Op b)=Matrix.reindex e e (f.value : Op a) := by
  change unitaryExtensionMatrix _ (f.block : Op Bool)=
    Matrix.reindex e e (unitaryExtensionMatrix _ (f.block : Op Bool))
  rw [reindex_unitaryExtensionMatrix,reindex_pair_inclusion]
  rfl

lemma twoLevelProduct_reindex {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (e : a ≃ b) (fs : List (TwoLevelFactor a)) :
    (twoLevelProduct (fs.map (TwoLevelFactor.reindex e)) : Op b)=
      Matrix.reindex e e (twoLevelProduct fs : Op a) := by
  induction fs with
  | nil => simp only [List.map_nil,twoLevelProduct_nil,reindex_one]
  | cons f fs ih =>
    rw [List.map_cons,twoLevelProduct_cons,TwoLevelFactor.reindex_value,ih,
      reindex_mul,twoLevelProduct_cons]

lemma exists_finite_twoLevel_factorization {a : Type} [Fintype a] [DecidableEq a]
    (mate : a → a) (hmate : ∀ i,i≠mate i) (U : Matrix.unitaryGroup a ℂ) :
    ∃ fs : List (TwoLevelFactor a),fs.length ≤ (Fintype.card a)^2+Fintype.card a ∧
      (twoLevelProduct fs : Op a)=(U : Op a) := by
  let e := Fintype.equivFin a
  let mate' : Fin (Fintype.card a) → Fin (Fintype.card a) := fun i => e (mate (e.symm i))
  have hm : ∀ i,i≠mate' i := by
    intro i he
    apply hmate (e.symm i)
    apply e.injective
    simpa only [Equiv.apply_symm_apply,mate'] using he
  obtain ⟨fs,hlen,hfs⟩ := exists_twoLevel_factorization mate' hm (reindexUnitaryHom e U)
  refine ⟨fs.map (TwoLevelFactor.reindex e.symm),by simpa only [List.length_map] using hlen,?_⟩
  rw [twoLevelProduct_reindex,hfs]
  ext i j
  simp only [reindexUnitaryHom_coe,Matrix.reindex_apply,Matrix.submatrix_apply,
    Equiv.symm_symm,Equiv.symm_apply_apply]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TwoLevelReindex
-- END Solutions.TwoLevelReindex

-- BEGIN Solutions.UnitaryCircuitSynthesis
section p2mFlat_Solutions_UnitaryCircuitSynthesis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma exists_twoLevelProductCircuit {n : ℕ} (fs : List (TwoLevelFactor (Bits n))) :
    ∃ C : Circuit n n,circuitSize C ≤ n+(267*n+195)*fs.length ∧
      (∀ i,(C.output i).val=i.val) ∧
      circuitUnitary C*inputEmbedding C=inputEmbedding C*(twoLevelProduct fs : Op (Bits n)) := by
  induction fs with
  | nil =>
    refine ⟨gateListCircuit [],by simp [circuitSize],fun _ => rfl,?_⟩
    simp only [twoLevelProduct_nil,Matrix.mul_one]
    change (1 : Op (Bits n))*inputEmbedding (gateListCircuit [])=inputEmbedding (gateListCircuit [])
    rw [Matrix.one_mul]
  | cons f fs ih =>
    obtain ⟨C,hsize,hout,hclean⟩ := ih
    obtain ⟨D,hsizeD,houtD,hcleanD,hchannelD⟩ := exists_twoLevelCircuit f.first f.second f.distinct f.block
    refine ⟨composeCircuit C D,?_,composeCircuit_prefix_output C D hout houtD,?_⟩
    · rw [composeCircuit_size,List.length_cons,Nat.mul_succ]
      omega
    · rw [twoLevelProduct_cons]
      exact composeCircuit_clean_intertwines C D hout _ _ hclean hcleanD

/-- Exact elementary-gate synthesis for a finite qubit unitary. The bound is
exponential only in the register width, and hence polynomial for logarithmic
local registers. All ancillary wires are returned to zero. -/
lemma exists_unitaryCircuit {n : ℕ} (hn : 0 < n) (U : Matrix.unitaryGroup (Bits n) ℂ) :
    ∃ C : Circuit n n,circuitSize C ≤ n+(267*n+195)*((2^n)^2+2^n) ∧
      (∀ i,(C.output i).val=i.val) ∧
      (circuitUnitary C*inputEmbedding C=inputEmbedding C*(U : Op (Bits n))) ∧
      ∀ X : Op (Bits n),circuitChannel C X=(U : Op (Bits n))*X*(U : Op (Bits n))ᴴ := by
  let t : Fin n := ⟨0,hn⟩
  let mate : Bits n → Bits n := notWireEquiv t
  have hm : ∀ x,x≠mate x := by
    intro x he
    have h := congrFun he t
    change x t=Function.update x t (!(x t)) t at h
    simp only [Function.update_self] at h
    cases hx : x t <;> rw [hx] at h <;> cases h
  obtain ⟨fs,hlen,hfs⟩ := exists_finite_twoLevel_factorization mate hm U
  have hc : Fintype.card (Bits n)=2^n := by
    simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  rw [hc] at hlen
  obtain ⟨C,hsize,hout,hclean⟩ := exists_twoLevelProductCircuit fs
  refine ⟨C,hsize.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hlen) n),hout,?_,?_⟩
  · simpa only [hfs] using hclean
  · intro X
    apply circuitChannel_clean_prefix C hout
    simpa only [hfs] using hclean

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_UnitaryCircuitSynthesis
-- END Solutions.UnitaryCircuitSynthesis

-- BEGIN Solutions.Sol_UnitarySynthesis
section p2mFlat_Solutions_Sol_UnitarySynthesis
set_option autoImplicit false
noncomputable section
open RandomDimReduction.Channel Matrix
open scoped ComplexConjugate

theorem solution {n : ℕ} (hn : 0 < n) (U : Matrix.unitaryGroup (Bits n) ℂ) :
    ∃ C : Circuit n n,circuitSize C ≤ n+(267*n+195)*((2^n)^2+2^n) ∧
      (∀ i,(C.output i).val=i.val) ∧
      (circuitUnitary C*inputEmbedding C=inputEmbedding C*(U : Op (Bits n))) ∧
      ∀ X : Op (Bits n),circuitChannel C X=(U : Op (Bits n))*X*(U : Op (Bits n))ᴴ :=
  exists_unitaryCircuit hn U
end
end p2mFlat_Solutions_Sol_UnitarySynthesis
-- END Solutions.Sol_UnitarySynthesis
