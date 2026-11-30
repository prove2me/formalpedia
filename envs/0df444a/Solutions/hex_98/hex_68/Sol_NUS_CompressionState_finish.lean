-- Prove2me | solution 1 for NUS.CompressionState.finish
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:01:05.482186+00:00
-- url     : https://prove2.me/submissions/60962717-0fd5-4513-860e-d5d86ce50b93

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
attribute [instance] PackedCompressionState.fintypeC PackedCompressionState.decEqC
  PackedCompressionState.fintypeV PackedCompressionState.decEqV
namespace NUS
namespace CompressionState
theorem _root_.solution {p n E : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
    {C : Type*} [Fintype C] [DecidableEq C]
    (st : CompressionState S P C Empty)
    (hcard : ((Fintype.card C : ℕ) : ℝ) ≤
      E * (Real.sqrt n + n / Real.log p))
    (hnorm : ∀ a : Fin n,
      ∑ c : C,
        |st.basis.repr (Submodule.Quotient.mk (Pi.single a 1)) (Sum.inl c)| ≤
          (n : ℤ) ^ E) :
    ∃ (K : ℕ) (Q : Submodule ℤ (Fin n → ℤ)),
      Q ≤ S.colLat P ∧
      (∀ (v : Fin n → ℤ) (c : ℤ), c ≠ 0 → c • v ∈ Q → v ∈ Q) ∧
      Module.finrank ℤ Q = n - K ∧
      ((K : ℝ) ≤ E * (Real.sqrt n + n / Real.log p)) ∧
      ∃ b : Module.Basis (Fin K) ℤ ((Fin n → ℤ) ⧸ Q),
        ∀ i : Fin n,
          ∑ k, |b.repr (Submodule.Quotient.mk (Pi.single i 1)) k| ≤
            (n : ℤ) ^ E := by
  classical
  let bC : Module.Basis C ℤ ((Fin n → ℤ) ⧸ st.Q) :=
    st.basis.reindex (Equiv.sumEmpty C Empty)
  let b : Module.Basis (Fin (Fintype.card C)) ℤ ((Fin n → ℤ) ⧸ st.Q) :=
    bC.reindex (Fintype.equivFin C)
  refine ⟨Fintype.card C, st.Q, st.le_colLat, st.primitive, ?_, hcard, b, ?_⟩
  · have hr := st.Q.finrank_quotient_add_finrank
    have hq : Module.finrank ℤ ((Fin n → ℤ) ⧸ st.Q) = Fintype.card C := by
      simpa using Module.finrank_eq_card_basis st.basis
    have ha : Module.finrank ℤ (Fin n → ℤ) = n := by
      simp
    have hr' : Fintype.card C + Module.finrank ℤ st.Q = n := by
      calc
        Fintype.card C + Module.finrank ℤ st.Q =
            Module.finrank ℤ ((Fin n → ℤ) ⧸ st.Q) + Module.finrank ℤ st.Q := by
              rw [hq]
        _ = Module.finrank ℤ (Fin n → ℤ) := hr
        _ = n := ha
    omega
  · intro i
    calc
      ∑ k, |b.repr (Submodule.Quotient.mk (Pi.single i 1)) k|
          = ∑ c : C,
              |st.basis.repr (Submodule.Quotient.mk (Pi.single i 1)) (Sum.inl c)| := by
            simp only [b, bC, Module.Basis.repr_reindex_apply]
            rw [← (Fintype.equivFin C).sum_comp]
            simp
      _ ≤ (n : ℤ) ^ E := hnorm i
end CompressionState
end NUS
