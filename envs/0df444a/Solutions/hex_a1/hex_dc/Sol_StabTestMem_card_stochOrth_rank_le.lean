-- Prove2me | solution 1 for StabTestMem.card_stochOrth_rank_le
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-03T23:59:48.339003+00:00
-- url     : https://prove2.me/submissions/c74fe166-c25b-4f30-953f-35625bd54f71

import Definitions.hex_0e.hex_23.Def_StabTestMem_IsStochOrth

open StabTestMem

namespace StabTestMemAux

variable {K : Type*} [Field K] {t r : ℕ}

theorem exists_B (V : Submodule K (Fin t → K)) (h : Module.finrank K V = r) :
    ∃ B : Matrix (Fin t) (Fin r) K, LinearMap.range B.mulVecLin = V := by
  have e : (Fin r → K) ≃ₗ[K] V :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, h])
  refine ⟨LinearMap.toMatrix' (V.subtype ∘ₗ e.toLinearMap), ?_⟩
  rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix', LinearMap.range_comp, LinearEquiv.range,
    Submodule.map_top, Submodule.range_subtype]

theorem exists_c (M : Matrix (Fin t) (Fin t) K) (B : Matrix (Fin t) (Fin r) K)
    (h : LinearMap.range M.mulVecLin ≤ LinearMap.range B.mulVecLin) :
    ∃ c : Matrix (Fin r) (Fin t) K, M = B * c := by
  have hex : ∀ j, ∃ v : Fin r → K, B.mulVec v = M.mulVec (Pi.single j 1) := fun j => by
    obtain ⟨v, hv⟩ := h (LinearMap.mem_range_self M.mulVecLin (Pi.single j 1))
    exact ⟨v, hv⟩
  choose v hv using hex
  refine ⟨Matrix.of fun k j => v j k, ?_⟩
  ext i j
  have h1 := congrFun (hv j) i
  rw [Matrix.mulVec_single_one] at h1
  rw [Matrix.mul_apply]
  simpa [Matrix.mulVec, dotProduct] using h1.symm

theorem range_T (O : Matrix (Fin t) (Fin t) K) (h1 : O * O.transpose = 1)
    (h2 : O.transpose * O = 1) :
    LinearMap.range ((1 + O).transpose).mulVecLin = LinearMap.range (1 + O).mulVecLin := by
  have e1 : (1 + O).transpose * O = 1 + O := by
    rw [Matrix.transpose_add, Matrix.transpose_one, add_mul, one_mul, h2, add_comm]
  have e2 : (1 + O) * O.transpose = (1 + O).transpose := by
    rw [add_mul, one_mul, h1, Matrix.transpose_add, Matrix.transpose_one, add_comm]
  apply le_antisymm
  · calc LinearMap.range ((1 + O).transpose).mulVecLin
        = LinearMap.range ((1 + O) * O.transpose).mulVecLin := by rw [e2]
      _ ≤ LinearMap.range (1 + O).mulVecLin := by
          rw [Matrix.mulVecLin_mul]
          exact LinearMap.range_comp_le_range _ _
  · calc LinearMap.range (1 + O).mulVecLin
        = LinearMap.range ((1 + O).transpose * O).mulVecLin := by rw [e1]
      _ ≤ LinearMap.range ((1 + O).transpose).mulVecLin := by
          rw [Matrix.mulVecLin_mul]
          exact LinearMap.range_comp_le_range _ _

open Classical in
/-- A chosen `t × r` matrix whose column space is `V` (when one exists). -/
noncomputable def Bf (t r : ℕ) (V : Submodule K (Fin t → K)) : Matrix (Fin t) (Fin r) K :=
  if h : ∃ B : Matrix (Fin t) (Fin r) K, LinearMap.range B.mulVecLin = V then h.choose else 0

open Classical in
/-- The code of `O`: a chosen `c` with `1 + O = B * c`, `B` the chosen basis matrix of the
column space of `1 + O`. -/
noncomputable def cf (r : ℕ) (O : Matrix (Fin t) (Fin t) K) : Matrix (Fin r) (Fin t) K :=
  if h : ∃ c : Matrix (Fin r) (Fin t) K,
      1 + O = Bf t r (LinearMap.range (1 + O).mulVecLin) * c then h.choose else 0

theorem key (O : Matrix (Fin t) (Fin t) K) (h1 : O * O.transpose = 1)
    (h2 : O.transpose * O = 1) (hr : (1 + O).rank = r) :
    1 + O = Bf t r (LinearMap.range (1 + O).mulVecLin) * cf r O ∧
      LinearMap.range (1 + O).mulVecLin = LinearMap.range ((cf r O).transpose).mulVecLin := by
  have hfin : Module.finrank K (LinearMap.range (1 + O).mulVecLin) = r := hr
  have hBex := exists_B (LinearMap.range (1 + O).mulVecLin) hfin
  have hB : LinearMap.range (Bf t r (LinearMap.range (1 + O).mulVecLin)).mulVecLin =
      LinearMap.range (1 + O).mulVecLin := by
    rw [Bf, dif_pos hBex]
    exact hBex.choose_spec
  have hcex := exists_c (1 + O) (Bf t r (LinearMap.range (1 + O).mulVecLin)) (by rw [hB])
  have hc : 1 + O = Bf t r (LinearMap.range (1 + O).mulVecLin) * cf r O := by
    have hcf : cf r O = hcex.choose := by rw [cf, dif_pos hcex]
    rw [hcf]
    exact hcex.choose_spec
  refine ⟨hc, ?_⟩
  have hMT : (1 + O).transpose =
      (cf r O).transpose * (Bf t r (LinearMap.range (1 + O).mulVecLin)).transpose := by
    rw [← Matrix.transpose_mul, ← hc]
  have hle : LinearMap.range (1 + O).mulVecLin ≤
      LinearMap.range ((cf r O).transpose).mulVecLin := by
    calc LinearMap.range (1 + O).mulVecLin
        = LinearMap.range ((1 + O).transpose).mulVecLin := (range_T O h1 h2).symm
      _ = LinearMap.range ((cf r O).transpose *
            (Bf t r (LinearMap.range (1 + O).mulVecLin)).transpose).mulVecLin := by rw [← hMT]
      _ ≤ LinearMap.range ((cf r O).transpose).mulVecLin := by
          rw [Matrix.mulVecLin_mul]
          exact LinearMap.range_comp_le_range _ _
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  rw [hfin]
  exact (LinearMap.finrank_range_le _).trans_eq (Module.finrank_fin_fun K)

end StabTestMemAux

open Classical in
theorem solution (t r : ℕ) :
    (Finset.univ.filter fun O : Matrix (Fin t) (Fin t) (ZMod 2) =>
      IsStochOrth O ∧ (1 + O).rank = r).card ≤ 2 ^ (r * t) := by
  have hinj : Set.InjOn (StabTestMemAux.cf (K := ZMod 2) (t := t) r)
      ↑(Finset.univ.filter fun O : Matrix (Fin t) (Fin t) (ZMod 2) =>
        IsStochOrth O ∧ (1 + O).rank = r) := by
    intro O1 hO1 O2 hO2 heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hO1 hO2
    obtain ⟨a1, b1⟩ := StabTestMemAux.key O1 hO1.1.1 hO1.1.2 hO1.2
    obtain ⟨a2, b2⟩ := StabTestMemAux.key O2 hO2.1.1 hO2.1.2 hO2.2
    have hV : LinearMap.range (1 + O1).mulVecLin = LinearMap.range (1 + O2).mulVecLin := by
      rw [b1, b2, heq]
    have h12 : 1 + O1 = 1 + O2 := by
      calc 1 + O1 = StabTestMemAux.Bf t r (LinearMap.range (1 + O1).mulVecLin) *
            StabTestMemAux.cf r O1 := a1
        _ = StabTestMemAux.Bf t r (LinearMap.range (1 + O2).mulVecLin) *
            StabTestMemAux.cf r O2 := by rw [hV, heq]
        _ = 1 + O2 := a2.symm
    exact add_left_cancel h12
  calc (Finset.univ.filter fun O : Matrix (Fin t) (Fin t) (ZMod 2) =>
        IsStochOrth O ∧ (1 + O).rank = r).card
      ≤ (Finset.univ : Finset (Matrix (Fin r) (Fin t) (ZMod 2))).card :=
        Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
    _ = 2 ^ (r * t) := by
        rw [Finset.card_univ]
        show Fintype.card (Fin r → Fin t → ZMod 2) = 2 ^ (r * t)
        rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin,
          ← pow_mul, mul_comm]
