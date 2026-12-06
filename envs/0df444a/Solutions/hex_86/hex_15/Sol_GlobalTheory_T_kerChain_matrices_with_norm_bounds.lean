-- Prove2me | solution 1 for GlobalTheory.T.kerChain_matrices_with_norm_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:39:58.687731+00:00
-- url     : https://prove2.me/submissions/7740bdce-9300-4594-b902-c55add6e873c

import Mathlib
import Definitions.hex_4c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerChainMatricesWithNormBounds
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerChainMatricesWithNormBoundsStatement
import Theorems.hex_c9.hex_05.Thm_GlobalTheory_DefRowsCB_exists_cbData
import Theorems.hex_45.hex_ac.Thm_GlobalTheory_DefRowsChain_sq_le_of
import Theorems.hex_19.hex_a8.Thm_GlobalTheory_T_opNormAt_pairing_sq_le_of_value_bound
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open Formalism.LatticeIndexTer (ph)
section Comparison₂
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K}
variable {Df : DefSide Bs} {Dc : DefCols Df} {u : Dc.Mem} {ch : ColChain Dc u} {Q : KerChain K}
theorem ChainTie.cpl_norm (T : ChainTie ch Q) (v : InfinitePlace K) (x : Fin (ch.c ⟨Q.n, by have := T.hmm; omega⟩) → K) :
    ((Formalism.HermitianLatticesTheory.normAt (Pi.basisFun K (Fin (ch.c ⟨Q.n + 1, by have := T.hmm; omega⟩))) (ch.X ⟨Q.n + 1, by have := T.hmm; omega⟩) v
        ((ch.Kj ⟨Q.n, by have := T.hmm; omega⟩).mulVec x) ^ 2 : ℝ) : ℂ) =
      Q.S₁.ipAt Q.hS₁ v (Q.cpl (T.coF Q.n le_rfl x)) (Q.cpl (T.coF Q.n le_rfl x)) := by
  rw [T.metL v, T.kerC x]
end Comparison₂
end Formalism.L2.DIV
end
end
section
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open Formalism.LatticeIndexTer (ph)
section Comparison₂
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K}
variable {Df : DefSide Bs} {Dc : DefCols Df} {u : Dc.Mem} {ch : ColChain Dc u} {Q : KerChain K}
theorem ChainTie.step_norm (T : ChainTie ch Q) (j : ℕ) (h : j < Q.n) (v : InfinitePlace K) (x : Fin (ch.c ⟨j, by have := T.hmm; omega⟩) → K) :
    ((Formalism.HermitianLatticesTheory.normAt (Pi.basisFun K (Fin (ch.c ⟨j + 1, by have := T.hmm; omega⟩))) (ch.X ⟨j + 1, by have := T.hmm; omega⟩) v
        ((ch.Kj ⟨j, by have := T.hmm; omega⟩).mulVec x) ^ 2 : ℝ) : ℂ) =
      famIpAt (Q.F (j + 1)) (Q.hF (j + 1)) v (Q.step j (T.coF j h.le x)) (Q.step j (T.coF j h.le x)) := by
  rw [T.metF (j + 1) h v, T.kerF j h x]
end Comparison₂
end Formalism.L2.DIV
end
end
section
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColRows
noncomputable section
namespace GlobalTheory.DefRowsChain
theorem rowsBody_of_framed : ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] (Bs : DefBase K) (Df : DefSide Bs) (Dc : DefCols Df) (u : Dc.Mem) (Q : KerChain K) (f0 : (Fin (Dc.a u) → K) →ₗ[K] (Q.F 0).Forms) (g : Q.S₁.EqFun →ₗ[K] Module.Dual K (Fin (Df.nV Bs.μ0) → K)) (Pl : Type) [Fintype Pl] [DecidableEq Pl] (R : RecNums Bs.J Pl) (hn : HtNums R (InfinitePlace K)) (no : Bs.J → ℕ) (X0 : InfinitePlace K → Matrix (Fin (Df.nV Bs.μ0)) (Fin (Df.nV Bs.μ0)) ℂ), (∀ v, IsUnit (Dc.Xc u v).det) → (∀ v x, ((Formalism.HermitianLatticesTheory.normAt (Pi.basisFun K (Fin (Dc.a u))) (Dc.Xc u) v x ^ 2 : ℝ) : ℂ) = famIpAt (Q.F 0) (Q.hF 0) v (f0 x) (f0 x)) → (∀ i, FamFramed (Q.F i) (Q.hF i)) → DatFramed Q.S₁ Q.hS₁ → (∀ φ F, Dc.Pt u Bs.μ0 φ F = g (Q.col (f0 φ)) F) → IsFrames Df X0 → FactorBounds Q no hn.sz → (∀ (v : InfinitePlace K) (ψ : Q.S₁.EqFun) F, v (g ψ F) ^ 2 ≤ Real.exp hn.hPn * (Q.S₁.ipAt Q.hS₁ v ψ ψ).re * Formalism.HermitianLatticesTheory.normAt (Pi.basisFun K (Fin (Df.nV Bs.μ0))) X0 v F ^ 2) → RowsBody Dc u Q f0 R := by
  intro K _ _ _ _ Bs Df Dc u Q f0 g Pl _ _ R hn no X0 h1 h2 h3 h4 h5 h6 h7 h8
  choose nF eF XF hXu hXi using h3
  obtain ⟨nS, eS, XS, hSu, hSi⟩ := h4
  let ch := chainOf Dc u Q f0 g no nF eF XF nS eS XS h1 hXu hSu h5
  let T := tieOf Dc u Q f0 g no nF eF XF nS eS XS h1 hXu hSu h5 h2 hXi hSi
  have hb : ∀ (j : Fin (Q.n + 1)) v (x : Fin (ch.c j.castSucc) → K),
      Formalism.HermitianLatticesTheory.normAt (Pi.basisFun K (Fin (ch.c j.succ))) (ch.X j.succ) v ((ch.Kj j).mulVec x) ^ 2 ≤
        Real.exp (tOf hn Q.n no j v) *
          Formalism.HermitianLatticesTheory.normAt (Pi.basisFun K (Fin (ch.c j.castSucc))) (ch.X j.castSucc) v x ^ 2 := by
    intro j
    induction j using Fin.lastCases with
    | last =>
      intro v x
      have hs : tOf hn Q.n no (Fin.last Q.n) v = ∑ l ∈ Finset.univ.filter (fun l => Q.n ≤ no l), hn.sz l v := by
        refine Finset.sum_congr (Finset.filter_congr fun l _ => ?_) fun _ _ => rfl
        simp only [Fin.ext_iff, Fin.val_last]
        omega
      rw [hs]
      refine sq_le_of _ _ _ _ _ (T.cpl_norm v x) (T.metF Q.n le_rfl v x) ?_
      exact h7.2 v _
    | cast i =>
      intro v x
      have hs : tOf hn Q.n no (Fin.castSucc i) v = ∑ l ∈ Finset.univ.filter (fun l => no l = i.val), hn.sz l v := by
        refine Finset.sum_congr (Finset.filter_congr fun l _ => ?_) fun _ _ => rfl
        simp only [Fin.ext_iff, Fin.val_castSucc]
        have := i.isLt
        omega
      rw [hs]
      refine sq_le_of _ _ _ _ _ (T.step_norm i.val i.isLt v x) (T.metF i.val i.isLt.le v x) ?_
      exact h7.1 i.val i.isLt v _
  obtain ⟨cb, hcb⟩ := GlobalTheory.DefRowsCB.exists_cbData K (Q.n + 1) ch.c ch.X ch.Kj
    (tOf hn Q.n no) ch.X_unit hb
  refine ⟨ch, T, fun _ => rfl, X0, h6, hn, fun v => ?_, cb, hcb⟩
  refine GlobalTheory.T.opNormAt_pairing_sq_le_of_value_bound K _ _ (ch.X (Fin.last ch.mm)) X0 ch.PtL v hn.hPn (ch.X_unit _ v) (h6 v).1 fun y F => ?_
  have hm := T.metL v y
  have e : Formalism.HermitianLatticesTheory.normAt (Pi.basisFun K (Fin (ch.c (Fin.last ch.mm)))) (ch.X (Fin.last ch.mm)) v y ^ 2 =
      (Q.S₁.ipAt Q.hS₁ v (T.coL y) (T.coL y)).re := by
    have := congrArg Complex.re hm
    rw [Complex.ofReal_re] at this
    exact this
  rw [e]
  exact h8 v (T.coL y) F
end GlobalTheory.DefRowsChain
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColRows
set_option maxHeartbeats 1000000
theorem solution : ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] (Bs : DefBase K) (Df : DefSide Bs) (Dc : DefCols Df) (u : Dc.Mem) (Q : KerChain K) (f0 : (Fin (Dc.a u) → K) →ₗ[K] (Q.F 0).Forms) (g : Q.S₁.EqFun →ₗ[K] Module.Dual K (Fin (Df.nV Bs.μ0) → K)) (Pl : Type) [Fintype Pl] [DecidableEq Pl] (R : RecNums Bs.J Pl) (hn : HtNums R (InfinitePlace K)) (no : Bs.J → ℕ) (X0 : InfinitePlace K → Matrix (Fin (Df.nV Bs.μ0)) (Fin (Df.nV Bs.μ0)) ℂ), (∀ v, IsUnit (Dc.Xc u v).det) → (∀ v x, ((Formalism.HermitianLatticesTheory.normAt (Pi.basisFun K (Fin (Dc.a u))) (Dc.Xc u) v x ^ 2 : ℝ) : ℂ) = famIpAt (Q.F 0) (Q.hF 0) v (f0 x) (f0 x)) → (∀ i, FamFramed (Q.F i) (Q.hF i)) → DatFramed Q.S₁ Q.hS₁ → (∀ φ F, Dc.Pt u Bs.μ0 φ F = g (Q.col (f0 φ)) F) → IsFrames Df X0 → FactorBounds Q no hn.sz → (∀ (v : InfinitePlace K) (ψ : Q.S₁.EqFun) F, v (g ψ F) ^ 2 ≤ Real.exp hn.hPn * (Q.S₁.ipAt Q.hS₁ v ψ ψ).re * Formalism.HermitianLatticesTheory.normAt (Pi.basisFun K (Fin (Df.nV Bs.μ0))) X0 v F ^ 2) → RowsBody Dc u Q f0 R := by
  first | exact @GlobalTheory.DefRowsChain.rowsBody_of_framed | exact GlobalTheory.DefRowsChain.rowsBody_of_framed | (intros; apply GlobalTheory.DefRowsChain.rowsBody_of_framed <;> assumption)
