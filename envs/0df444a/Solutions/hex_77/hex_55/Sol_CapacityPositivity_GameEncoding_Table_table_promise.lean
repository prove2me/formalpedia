-- Prove2me | solution 1 for CapacityPositivity.GameEncoding.Table.table_promise
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-13T16:41:42.292836+00:00
-- url     : https://prove2.me/submissions/d85b233f-b202-4a7e-a329-f4250289187e

import Definitions.hex_ec.hex_a9.Def_QPCGames
import Definitions.hex_a8.hex_f0.Def_MIPRE_Foundations_GameDescription
import Definitions.hex_98.hex_c7.Def_MIPRE_Foundations_RegisterReindex
import Definitions.hex_bd.hex_3a.Def_MIPRE_Foundations_StrategyDilation
import Definitions.hex_3d.hex_db.Def_MIPRE_Foundations_Pipeline_Compress
import Definitions.hex_65.hex_89.Def_MIPRE_Foundations_Cost_Universal_B
import Theorems.hex_d4.hex_d7.Thm_MIPRE_Halting_halting_reduction_both_of
import Theorems.hex_ad.hex_7c.Thm_MIPRE_Introspection_nonempty_seven
import Theorems.hex_78.hex_2f.Thm_MIPRE_AnswerReduction_nonempty_five
import Theorems.hex_3a.hex_2d.Thm_MIPRE_Repetition_nonempty_seven
import Theorems.hex_7c.hex_4b.Thm_MIPRE_TensorProductStrategy_value_eq_povmValue
import Theorems.hex_36.hex_d5.Thm_MIPRE_exists_projective_dilation
import Theorems.hex_9e.hex_7a.Thm_MIPRE_POVM_posSemidef
import Theorems.hex_64.hex_1e.Thm_MIPRE_POVM_sum_val
import Theorems.hex_aa.hex_ef.Thm_MIPRE_POVM_ext_prime
import Theorems.hex_e9.hex_d4.Thm_MIPRE_ancillaEmbed_isometry

/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under the Apache 2.0 license.
The measurement lemmas below are adapted for the Prove2Me version of
MIPRE from its StrategyDilation, Sandwich, OpBound, RegisterReindex and
POVMDomination modules. The public result on projective dilations
supplies the projective measurements for a general POVM strategy.
-/
namespace MIPRE
section
open Matrix
open scoped ComplexOrder Kronecker MatrixOrder
/-- Pulling a Born-rule expectation back along a linear map `W` conjugates the observable:
`⟨Wv| M |Wv⟩ = ⟨v| Wᴴ M W |v⟩`. With `W` an isometry and `M` a projection this is how a
dilated projective measurement compresses back to the POVM it came from. -/
theorem dotProduct_mulVec_conj {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix κ ι ℂ) (M : Matrix κ κ ℂ) (v : ι → ℂ) :
    star (W *ᵥ v) ⬝ᵥ (M *ᵥ (W *ᵥ v)) = star v ⬝ᵥ ((Wᴴ * (M * W)) *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]
end
end MIPRE

namespace MIPRE
noncomputable section
open Finset Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option linter.unusedSectionVars false
variable {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
variable {Anc Bnc : Type*} [Fintype Anc] [DecidableEq Anc] [Fintype Bnc] [DecidableEq Bnc]
/-- **The Born rule on the twice-extended state is the Born rule of the two compressions.** -/
theorem bornProb_extVec2 (ψ : dA × dB → ℂ) (a₀ : Anc) (b₀ : Bnc)
    (EA : Matrix (dA × Anc) (dA × Anc) ℂ) (EB : Matrix (dB × Bnc) (dB × Bnc) ℂ) :
    bornProb (extVec2 ψ a₀ b₀) EA EB
      = bornProb ψ ((ancillaEmbed dA a₀)ᴴ * (EA * ancillaEmbed dA a₀))
          ((ancillaEmbed dB b₀)ᴴ * (EB * ancillaEmbed dB b₀)) := by
  rw [bornProb, bornProb, extVec2, dotProduct_mulVec_conj]
  congr 2
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
end
end MIPRE

namespace MIPRE
section
open Matrix Kronecker
open scoped ComplexOrder MatrixOrder
variable {dA dB Anc Bnc : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
  [Fintype Anc] [DecidableEq Anc] [Fintype Bnc] [DecidableEq Bnc]
/-- `bornProb_extVec2`, with the compressions named. -/
theorem bornProb_extVec2_ancCompress (ψ : dA × dB → ℂ) (a₀ : Anc) (b₀ : Bnc)
    (EA : Matrix (dA × Anc) (dA × Anc) ℂ) (EB : Matrix (dB × Bnc) (dB × Bnc) ℂ) :
    bornProb (extVec2 ψ a₀ b₀) EA EB
      = bornProb ψ (ancCompress a₀ EA) (ancCompress b₀ EB) :=
  bornProb_extVec2 ψ a₀ b₀ EA EB
end
end MIPRE

namespace MIPRE
section
open Matrix Kronecker
open scoped ComplexOrder MatrixOrder
variable {dA dB Anc Bnc : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
  [Fintype Anc] [DecidableEq Anc] [Fintype Bnc] [DecidableEq Bnc]
variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
/-- **A strategy on the twice-extended state has the value of its compression.** -/
theorem povmValue_extVec2 (G : Game X Y A B) (ψ : dA × dB → ℂ) (a₀ : Anc) (b₀ : Bnc)
    (MA : X → POVM A (dA × Anc)) (MB : Y → POVM B (dB × Bnc)) :
    povmValue G (extVec2 ψ a₀ b₀) MA MB
      = povmValue G ψ (fun x => (MA x).compress a₀) (fun y => (MB y).compress b₀) := by
  unfold povmValue condWin
  simp only [POVM.compress_mats, bornProb_extVec2_ancCompress]
end
end MIPRE

namespace MIPRE
section
open Matrix Kronecker
open scoped ComplexOrder MatrixOrder
variable {X A d : Type*} [Fintype A] [DecidableEq A] [Fintype d] [DecidableEq d]
/-- **Naimark dilation of a question-indexed family of POVMs**: a projective family on `d × A`
whose compression by `|a₀⟩` is the given family, question by question. -/
theorem exists_projective_dilation_povm (M : X → POVM A d) (a₀ : A) :
    ∃ P : ProjectiveMeasurement X A (Matrix (d × A) (d × A) ℂ),
      ∀ x, (P.toPOVM x).compress a₀ = M x := by
  obtain ⟨P, hsa, hidem, hsum, hcomp⟩ := exists_projective_dilation a₀
    (E := fun x a => ((M x).mats a).val) (fun x a => (M x).posSemidef a)
    (fun x => POVM.sum_val (M x))
  exact ⟨⟨P, hsa, hidem, hsum⟩, fun x => POVM.ext_prime fun a => hcomp x a⟩
end
end MIPRE

namespace MIPRE
open Matrix Kronecker
open scoped ComplexOrder MatrixOrder
section
variable {N : Type*} [Fintype N]
theorem star_mulVec_dotProduct {M : Type*} [Fintype M] (A B : Matrix M N ℂ) (v : N → ℂ) :
    star (A *ᵥ v) ⬝ᵥ (B *ᵥ v) = star v ⬝ᵥ ((Aᴴ * B) *ᵥ v) := by
  rw [Matrix.star_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec]
end

section
variable {dA dB Anc Bnc : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Fintype Anc] [DecidableEq Anc] [Fintype Bnc] [DecidableEq Bnc]
theorem ancillaEmbed_kron_isometry2 (a₀ : Anc) (b₀ : Bnc) :
    (((ancillaEmbed dA a₀) ⊗ₖ (ancillaEmbed dB b₀))ᴴ
        * ((ancillaEmbed dA a₀) ⊗ₖ (ancillaEmbed dB b₀)))
      = (1 : Matrix (dA × dB) (dA × dB) ℂ) := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ancillaEmbed_isometry,
    ancillaEmbed_isometry, Matrix.one_kronecker_one]

theorem extVec2_unit {ψ : dA × dB → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (a₀ : Anc) (b₀ : Bnc) :
    star (extVec2 ψ a₀ b₀) ⬝ᵥ extVec2 ψ a₀ b₀ = 1 := by
  rw [extVec2, star_mulVec_dotProduct, ancillaEmbed_kron_isometry2, Matrix.one_mulVec, hψ]
end

section
variable {dA dB dA' dB' : Type*}
theorem reindex_kronecker_reindex (eA : dA ≃ dA') (eB : dB ≃ dB') (M : Matrix dA dA ℂ)
    (N : Matrix dB dB ℂ) :
    Matrix.reindex eA eA M ⊗ₖ Matrix.reindex eB eB N
      = Matrix.reindex (Equiv.prodCongr eA eB) (Equiv.prodCongr eA eB) (M ⊗ₖ N) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, kroneckerMap_apply]

variable [Fintype dA] [Fintype dB] [Fintype dA'] [Fintype dB']

/-- **The Born rule is invariant under reindexing.** -/
theorem quadForm_reindex (eA : dA ≃ dA') (eB : dB ≃ dB') (ψ : dA × dB → ℂ)
    (M : Matrix dA dA ℂ) (N : Matrix dB dB ℂ) :
    star (reindexVec eA eB ψ) ⬝ᵥ
        ((Matrix.reindex eA eA M ⊗ₖ Matrix.reindex eB eB N) *ᵥ reindexVec eA eB ψ)
      = star ψ ⬝ᵥ ((M ⊗ₖ N) *ᵥ ψ) := by
  set E := Equiv.prodCongr eA eB with hE
  rw [reindex_kronecker_reindex, reindexVec, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  have hcomp : (ψ ∘ E.symm) ∘ E.symm.symm = ψ := by
    rw [Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  rw [hcomp]
  show ∑ p, star ψ (E.symm p) * ((M ⊗ₖ N) *ᵥ ψ) (E.symm p)
    = ∑ p, star ψ p * ((M ⊗ₖ N) *ᵥ ψ) p
  exact Equiv.sum_comp E.symm fun p => star ψ p * ((M ⊗ₖ N) *ᵥ ψ) p
theorem bornProb_reindex (eA : dA ≃ dA') (eB : dB ≃ dB') (ψ : dA × dB → ℂ)
    (EA : Matrix dA dA ℂ) (EB : Matrix dB dB ℂ) :
    bornProb (reindexVec eA eB ψ) (Matrix.reindex eA eA EA) (Matrix.reindex eB eB EB)
      = bornProb ψ EA EB := by
  rw [bornProb, bornProb, quadForm_reindex]

variable [DecidableEq dA] [DecidableEq dB] [DecidableEq dA'] [DecidableEq dB']
variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- **The value of a strategy is invariant under reindexing its registers.** -/
theorem povmValue_reindex (eA : dA ≃ dA') (eB : dB ≃ dB') (G : Game X Y A B)
    (ψ : dA × dB → ℂ) (MA : X → POVM A dA) (MB : Y → POVM B dB) :
    povmValue G (reindexVec eA eB ψ) (fun x => (MA x).reindex eA) (fun y => (MB y).reindex eB)
      = povmValue G ψ MA MB := by
  unfold povmValue condWin
  simp only [POVM.reindex_mats, bornProb_reindex]
theorem TensorProductStrategy.value_ofProjective (G : Game X Y A B) (ψ : dA × dB → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) (PA : ProjectiveMeasurement X A (Matrix dA dA ℂ))
    (PB : ProjectiveMeasurement Y B (Matrix dB dB ℂ)) :
    (TensorProductStrategy.ofProjective G ψ hψ PA PB).value
      = povmValue G ψ (fun x => PA.toPOVM x) (fun y => PB.toPOVM y) := by
  rw [TensorProductStrategy.value_eq_povmValue]
  exact povmValue_reindex (Fintype.equivFin dA) (Fintype.equivFin dB) G ψ
    (fun x => PA.toPOVM x) (fun y => PB.toPOVM y)
end

section Tensor

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

/-- **The value of a POVM strategy on a unit vector is at most `val*`.** -/
theorem povmValue_le_quantumValue (G : Game X Y A B) (ψ : dA × dB → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (MA : X → POVM A dA) (MB : Y → POVM B dB) : povmValue G ψ MA MB ≤ quantumValue G := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · have h0 : povmValue G ψ MA MB = 0 := by
      simp only [povmValue, condWin, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
        Finset.sum_const_zero]
    rw [h0]
    exact quantumValue_nonneg G
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b₀⟩⟩
  · have h0 : povmValue G ψ MA MB = 0 := by
      simp only [povmValue, condWin, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
        Finset.sum_const_zero]
    rw [h0]
    exact quantumValue_nonneg G
  obtain ⟨PA, hPA⟩ := exists_projective_dilation_povm MA a₀
  obtain ⟨PB, hPB⟩ := exists_projective_dilation_povm MB b₀
  have hv : povmValue G (extVec2 ψ a₀ b₀) (fun x => PA.toPOVM x) (fun y => PB.toPOVM y) =
      povmValue G ψ MA MB := by
    rw [povmValue_extVec2]
    simp only [hPA, hPB]
  rw [← hv, ← TensorProductStrategy.value_ofProjective G _ (extVec2_unit hψ a₀ b₀) PA PB]
  exact le_ciSup (TensorProductStrategy.bddAbove_range_value G) _

end Tensor

end MIPRE

namespace CapacityPositivity

open HaltingGameValue MIPRE

/-- A value of one supplies a strategy above the fixed threshold even when
the supremum is unattained. Soundness holds pointwise for every PVM pair. -/
theorem strategies_of_values
    (h : ∃ g : Nat.Partrec.Code → GameData, Computable g ∧
      ∀ c, ((c.eval 0).Dom →
        gameValue (g c).toGame = 1 ∧ quantumValue (g c).game = 1) ∧
        (¬(c.eval 0).Dom →
          gameValue (g c).toGame ≤ 1 / 2 ∧ quantumValue (g c).game ≤ 1 / 2)) :
    ∃ g : Nat.Partrec.Code → GameData, Computable g ∧
      ∀ c, ((c.eval 0).Dom →
        ∃ S : HaltingGameValue.SyncStrategy (g c).toGame,
          9 / 10 < strategyValue (g c).toGame S) ∧
        (¬(c.eval 0).Dom →
          ∀ S : TensorProductStrategy (g c).game, S.value ≤ 1 / 2) := by
  obtain ⟨g, hg, h⟩ := h
  refine ⟨g, hg, fun c => ⟨fun hc => ?_, fun hc S => ?_⟩⟩
  · by_contra hnone
    have hle : gameValue (g c).toGame ≤ 9 / 10 :=
      Real.iSup_le (fun S => le_of_not_gt fun ht => hnone ⟨S, ht⟩) (by norm_num)
    rw [((h c).1 hc).1] at hle
    norm_num at hle
  · exact (le_ciSup (TensorProductStrategy.bddAbove_range_value (g c).game) S).trans
      ((h c).2 hc).2

end CapacityPositivity





namespace CapacityPositivity

open HaltingGameValue MIPRE

/-- One computable finite game table gives both value bounds. -/
theorem game_values :
    ∃ g : Nat.Partrec.Code → GameData, Computable g ∧
      ∀ c, ((c.eval 0).Dom →
        gameValue (g c).toGame = 1 ∧ quantumValue (g c).game = 1) ∧
        (¬(c.eval 0).Dom →
          gameValue (g c).toGame ≤ 1 / 2 ∧ quantumValue (g c).game ≤ 1 / 2) :=
  Halting.halting_reduction_both_of
    (MIPRE.GapCompression.ofPipeline MIPRE.Introspection.nonempty_seven.some
      MIPRE.AnswerReduction.nonempty_five.some MIPRE.Repetition.nonempty_seven.some)
    Cost.selfUniversal

/-- The high case admits a synchronous witness. The low case covers every
finite tensor-product strategy with projective measurements. -/
theorem game_strategies :
    ∃ g : Nat.Partrec.Code → GameData, Computable g ∧
      ∀ c, ((c.eval 0).Dom →
        ∃ S : HaltingGameValue.SyncStrategy (g c).toGame,
          9 / 10 < strategyValue (g c).toGame S) ∧
        (¬(c.eval 0).Dom →
          ∀ S : TensorProductStrategy (g c).game, S.value ≤ 1 / 2) :=
  strategies_of_values game_values

/-- Dilation transfers the soundness bound to arbitrary finite POVMs.
The original game table and synchronous witness stay fixed. -/
theorem game_povm_strategies :
    ∃ g : Nat.Partrec.Code → GameData, Computable g ∧
      ∀ c, ((c.eval 0).Dom →
        ∃ S : HaltingGameValue.SyncStrategy (g c).toGame,
          9 / 10 < strategyValue (g c).toGame S) ∧
        (¬(c.eval 0).Dom →
          ∀ (dA dB : ℕ) (ψ : Fin dA × Fin dB → ℂ), dotProduct (star ψ) ψ = 1 →
          ∀ (MA : Fin ((g c).nX + 1) → MIPRE.POVM (Fin ((g c).nA + 1)) (Fin dA))
            (MB : Fin ((g c).nX + 1) → MIPRE.POVM (Fin ((g c).nA + 1)) (Fin dB)),
            povmValue (g c).game ψ MA MB ≤ 1 / 2) := by
  obtain ⟨g, hg, h⟩ := game_strategies
  refine ⟨g, hg, fun c => ⟨(h c).1, ?_⟩⟩
  intro hc dA dB ψ hψ MA MB
  have hle : quantumValue (g c).game ≤ 1 / 2 :=
    Real.iSup_le ((h c).2 hc) (by norm_num)
  exact (povmValue_le_quantumValue (g c).game ψ hψ MA MB).trans hle

end CapacityPositivity





/-!
# From the MIPRE game theorem to a promise on coded tables

Turn the pair of POVMs in a table strategy into the self-adjoint subtype
required upstream. The normalized trace and the tensor vector conventions
then agree term by term with the two game scores.
-/

noncomputable section
namespace CapacityPositivity.GameEncoding

open Matrix HaltingGameValue MIPRE
open scoped ComplexOrder MatrixOrder Kronecker

variable {d : ℕ}

namespace Table

private abbrev table (g : GameData) : Table := GameData.equivTuple g

private theorem table_weight (g : GameData) (x y : Fin (g.nX + 1)) :
    (table g).μ x y = g.toGame.μ x y := by
  change (if g.totalWeight = 0 then (if x.val = 0 ∧ y.val = 0 then 1 else 0)
    else (g.questionWeight x.val y.val : ℝ) / (g.totalWeight : ℝ)) = _
  change _ = g.game.μ x y
  rw [GameData.game_μ]
  have zero (z : Fin (g.nX + 1)) : z.val = 0 ↔ z = 0 :=
    ⟨fun h => Fin.ext h, fun h => h ▸ rfl⟩
  simp only [zero]

private theorem table_μ (g : GameData) : (table g).μ = g.toGame.μ :=
  funext fun x => funext fun y => table_weight g x y

private theorem high_of_sync (g : GameData) (S : HaltingGameValue.SyncStrategy g.toGame)
    (hs : 9 / 10 < strategyValue g.toGame S) : (table g).High := by
  let E : (table g).Effects S.d := fun x a => ((S.povm x).mats a).val
  refine ⟨S.d,S.d_pos,E,⟨?_,?_⟩,S.projective,?_⟩
  · exact fun x a => Matrix.nonneg_iff_posSemidef.mp
      (Subtype.coe_le_coe.mpr ((S.povm x).nonneg a))
  · intro x
    have h := congrArg Subtype.val (S.povm x).normalized
    rwa [AddSubmonoidClass.coe_finsetSum, selfAdjoint.val_one] at h
  · refine hs.trans_eq ?_
    rw [value, table_μ]
    simp only [strategyValue, Finset.mul_sum, ← mul_assoc]
    rfl

private def povm (t : Table) (E : t.Effects d) (h : t.Normalized E) (x : Fin t.questions) :
    MIPRE.POVM (Fin t.answers) (Fin d) where
  mats a := ⟨E x a,selfAdjoint.mem_iff.mpr (h.1 x a).isHermitian⟩
  nonneg a := Subtype.coe_le_coe.mp (h.1 x a).nonneg
  normalized := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact h.2 x

private theorem value_eq (g : GameData) (S : (table g).Play d) :
    (table g).value S.prob = povmValue g.game (vector S.ψ)
      (povm _ S.left S.alice) (povm _ S.right S.bob) := by
  rw [value, table_μ]
  simp only [Play.prob, born_tensor, povmValue, condWin, bornProb]
  rfl

theorem table_promise_of_povm
    (h :
    ∃ g : Nat.Partrec.Code → GameData, Computable g ∧
      ∀ c, ((c.eval 0).Dom →
        ∃ S : HaltingGameValue.SyncStrategy (g c).toGame,
          9 / 10 < strategyValue (g c).toGame S) ∧
        (¬(c.eval 0).Dom →
          ∀ (dA dB : ℕ) (ψ : Fin dA × Fin dB → ℂ), dotProduct (star ψ) ψ = 1 →
          ∀ (MA : Fin ((g c).nX + 1) → MIPRE.POVM (Fin ((g c).nA + 1)) (Fin dA))
            (MB : Fin ((g c).nX + 1) → MIPRE.POVM (Fin ((g c).nA + 1)) (Fin dB)),
            povmValue (g c).game ψ MA MB ≤ 1 / 2)) :
    ∃ T, Promise T := by
  obtain ⟨g,hg,h⟩ := h
  have he : Primrec table := Primrec.of_equiv (e := GameData.equivTuple)
  refine ⟨table ∘ g, he.to_comp.comp hg, fun c => ⟨?_,?_⟩⟩
  · intro hc
    obtain ⟨S,hS⟩ := (h c).1 hc
    exact high_of_sync (g c) S hS
  · intro hc d S
    have hu : dotProduct (star (vector S.ψ)) (vector S.ψ) = 1 := by
      rw [vector_unit, S.unit, Complex.ofReal_one]
    exact (value_eq (g c) S).trans_le ((h c).2 hc d d _ hu _ _)

end Table
end CapacityPositivity.GameEncoding

end

open CapacityPositivity CapacityPositivity.GameEncoding

theorem solution : ∃ T, Table.Promise T :=
  Table.table_promise_of_povm game_povm_strategies
