-- Prove2me | solution 1 for GlobalTheory.T.gridRowRealParameter_succ_allPlus_lowestWeights
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:11:45.234661+00:00
-- url     : https://prove2.me/submissions/cf7231dd-f280-4941-a9f1-85cd4f0403b4

import Mathlib
import Definitions.hex_da.hex_66.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridRowRealParameterSuccAllPlusLowestWeights
import Definitions.hex_11.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NodeYPredEqChainVertexAtRowZeroLast
import Definitions.hex_42.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastStepParametersPartitionExtendedByZeros
import Definitions.hex_1d.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridRowRealParameterSuccAllPlusLowestWeightsStatement
import Theorems.hex_14.hex_08.Thm_GlobalTheory_ChiGrid_even_rankX
import Theorems.hex_b9.hex_9c.Thm_GlobalTheory_ColParam_card_weightX
import Theorems.hex_9b.hex_92.Thm_GlobalTheory_ColParam_e_eq
import Theorems.hex_70.hex_9f.Thm_GlobalTheory_ColParam_enum_plus
import Theorems.hex_14.hex_0c.Thm_GlobalTheory_ColParam_inCoset_weightX
import Theorems.hex_8a.hex_47.Thm_GlobalTheory_ColParam_shape_below
import Theorems.hex_ad.hex_83.Thm_GlobalTheory_ColParam_weightX_above
import Theorems.hex_9d.hex_c3.Thm_GlobalTheory_LastStepParam_lowK_allPos
import Theorems.hex_59.hex_b7.Thm_GlobalTheory_SignedHC_GridData_weightX_succ
import Theorems.hex_e3.hex_f2.Thm_GlobalTheory_SignedHC_mem_block
import Theorems.hex_a7.hex_15.Thm_P2M_GlobalTheory_LastStepParam_sub_mono__1d189ce074e3
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
namespace GlobalTheory.SignedHC
end GlobalTheory.SignedHC
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.Chain GlobalTheory.CompactHowe Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.ColParam
open GlobalTheory.Grid Finset
theorem colPar : ∀ (D : D7) (j : ℕ) (hj : j < D.R.m) (τ : D.what₂.Tau) (n N : ℕ) (lam : Fin n → ℝ) (ε : Fin n → Bool) (lam' : Fin N → ℝ) (ε' : Fin N → Bool), Formalism.L2.Theta.IsEnum (GlobalTheory.Grid.parXp D j τ) lam ε → Formalism.L2.Theta.IsEnum (GlobalTheory.Grid.parXp D (j + 1) τ) lam' ε' → ε = Formalism.MainNotions.S.allPos n ∧ ε' = Formalism.MainNotions.S.allPos N ∧ ∃ x₁ x₃ : ℤ, (x₁ : ℚ) = -(D.hc τ).e ⟨j, hj⟩ + (n : ℚ) / 2 ∧ (x₃ : ℚ) = -((N : ℚ) / 2 + -(D.hc τ).e ⟨j, hj⟩) ∧ ∃ (hn : n ≤ N) (ν : Fin N → ℕ), Antitone ν ∧ (∀ b : Fin N, n ≤ (b : ℕ) → ν b = 0) ∧ (∀ a, Formalism.QuantumDeterminants.lowK (Formalism.MainNotions.S.allPos n) lam a = -(x₃ : ℝ) + ν (Fin.castLE hn a)) ∧ ∀ b, Formalism.QuantumDeterminants.lowK (Formalism.MainNotions.S.allPos N) lam' b = (x₁ : ℝ) + ν b := by
  intro D j hj τ n N lam ε lam' ε' hE hE'
  have hj' : j + 1 ≤ D.R.m := hj
  obtain ⟨s, hs⟩ := D.R.t_odd
  have htR : (D.R.t : ℝ) = 2 * s + 1 := by rw [hs]; push_cast; ring
  have htQ : (D.R.t : ℚ) = 2 * s + 1 := by rw [hs]; push_cast; ring
  set e : ℤ := (grid D τ).e (j + 1) with he_def
  have hce : (e : ℚ) = (D.hc τ).e ⟨j, hj⟩ := by
    have := e_eq D τ (l := j + 1) (by omega) hj'
    simp only [Nat.add_sub_cancel] at this
    exact this
  have hB : (grid D τ).blockMPlus (j + 1) = TPar.block (-(e : ℚ)) (D.R.t + 1) := rfl
  have hX : parXp D j τ = GlobalTheory.SignedHC.plus ((grid D τ).weightX j) := rfl
  have hX' : parXp D (j + 1) τ =
      GlobalTheory.SignedHC.plus ((grid D τ).weightX j ∪ TPar.block (-(e : ℚ)) (D.R.t + 1)) := by
    show GlobalTheory.SignedHC.plus ((grid D τ).weightX (j + 1)) = _
    rw [(grid D τ).weightX_succ, hB]
  rw [hX] at hE
  rw [hX'] at hE'
  obtain ⟨hε, hcard, hr⟩ := enum_plus hE
  obtain ⟨hε', hcard', hr'⟩ := enum_plus hE'
  have htop : -(e : ℚ) + (D.R.t : ℚ) / 2 ∈ (grid D τ).blockMPlus (j + 1) := by
    rw [hB]; exact GlobalTheory.SignedHC.mem_block.2 ⟨0, by omega, by push_cast; ring⟩
  have habove : ∀ x ∈ (grid D τ).weightX j, -(e : ℚ) + (D.R.t : ℚ) / 2 + 1 ≤ x := by
    intro x hx
    have hlt := weightX_above D τ hj' hx htop
    obtain ⟨z, hz⟩ := inCoset_weightX D τ j x hx
    rw [hz, htQ] at hlt ⊢
    have : ((-e + s : ℤ) : ℚ) < z := by push_cast; linarith
    have h2 : -e + s < z := by exact_mod_cast this
    have h3 : ((-e + s + 1 : ℤ) : ℚ) ≤ z := by exact_mod_cast Int.add_one_le_iff.2 h2
    push_cast at h3
    linarith
  have hdisj : Disjoint ((grid D τ).weightX j) (TPar.block (-(e : ℚ)) (D.R.t + 1)) :=
    disjoint_left.2 fun x hx hy => (weightX_above D τ hj' hx (by rw [hB]; exact hy)).ne rfl
  have hN : N = n + (D.R.t + 1) := by
    rw [← hcard', card_union_of_disjoint hdisj, hcard, GlobalTheory.SignedHC.card_block]
  have hne : Even n := by
    rw [← hcard, card_weightX D τ (by omega)]; exact GlobalTheory.ChiGrid.even_rankX D j
  subst hN
  refine ⟨hε, hε', ?_⟩
  obtain ⟨p, hp⟩ := hne
  have hpR : (n : ℝ) = 2 * p := by rw [hp]; push_cast; ring
  have hpQ : (n : ℚ) = 2 * p := by rw [hp]; push_cast; ring
  have hz0 : ∀ a, ∃ z : ℤ, lam a = (z : ℝ) + 1 / 2 := fun a => by
    obtain ⟨y, hy, hya⟩ := (hr (lam a)).1 ⟨a, rfl⟩
    obtain ⟨z, hz⟩ := inCoset_weightX D τ j y hy
    exact ⟨z, by rw [hya, hz]; push_cast; ring⟩
  choose z hz using hz0
  have hzb : ∀ a, -e + s + 1 ≤ z a := fun a => by
    obtain ⟨y, hy, hya⟩ := (hr (lam a)).1 ⟨a, rfl⟩
    have h1 := habove y hy
    have h3 : ((-(e : ℚ) + (D.R.t : ℚ) / 2 + 1 : ℚ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast h1
    push_cast at h3
    rw [htR, ← hya, hz] at h3
    have h4 : ((-e + s + 1 : ℤ) : ℝ) ≤ z a := by push_cast; linarith
    exact_mod_cast h4
  have hzanti : StrictAnti z := fun a b hab => by
    have := hE.1 hab
    rw [hz, hz] at this
    have : (z b : ℝ) < z a := by linarith
    exact_mod_cast this
  set c : ℝ := -(e : ℝ) + s + 1 / 2 with hc
  have hshape := shape_below c lam hE.1 (fun a => by
      have := hzb a
      have h : ((-e + s + 1 : ℤ) : ℝ) ≤ z a := by exact_mod_cast this
      push_cast at h
      rw [hz, hc]; linarith) lam' hE'.1 (fun x => by
      rw [hr' x, hr x]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rcases mem_union.1 hy with hy | hy
        · exact .inl ⟨y, hy, rfl⟩
        · obtain ⟨d, hd, rfl⟩ := GlobalTheory.SignedHC.mem_block.1 hy
          refine .inr ⟨d, hd, ?_⟩
          push_cast
          rw [htR, hc]; ring
      · rintro (⟨y, hy, rfl⟩ | ⟨d, hd, rfl⟩)
        · exact ⟨y, mem_union_left _ hy, rfl⟩
        · refine ⟨-(e : ℚ) + (((D.R.t + 1 : ℕ) : ℚ) - 1) / 2 - d,
            mem_union_right _ (GlobalTheory.SignedHC.mem_block.2 ⟨d, hd, rfl⟩), ?_⟩
          push_cast
          rw [htR, hc]; ring)
  let ν : Fin (n + (D.R.t + 1)) → ℕ := fun b =>
    if h : (b : ℕ) < n then (z ⟨b, h⟩ + (b : ℕ) + e - n - s).toNat else 0
  have hmono : ∀ a b : Fin n, a ≤ b → z b + (b : ℕ) ≤ z a + (a : ℕ) := fun a b hab => by
    have := GlobalTheory.LastStepParam.sub_mono' (z := fun a => -z a) (fun x y hxy => by simpa using hzanti hxy) hab
    try simp only at this
    omega
  have hpos : ∀ a : Fin n, 0 ≤ z a + (a : ℕ) + e - n - s := fun a => by
    have ha := a.2
    have h1 := hmono a ⟨n - 1, by omega⟩ (Fin.mk_le_mk.2 (by omega) : (⟨a, a.2⟩ : Fin n) ≤ ⟨n - 1, by omega⟩)
    have h2 := hzb ⟨n - 1, by omega⟩
    try simp only at h1
    omega
  have hν : ∀ (b : Fin (n + (D.R.t + 1))) (h : (b : ℕ) < n), (ν b : ℝ) = z ⟨b, h⟩ + ((b : ℕ) : ℝ) + e - n - s := by
    intro b h
    have : ((ν b : ℕ) : ℤ) = z ⟨b, h⟩ + (b : ℕ) + e - n - s := by
      simp only [ν, dif_pos h]
      exact Int.toNat_of_nonneg (hpos ⟨b, h⟩)
    have : ((ν b : ℕ) : ℝ) = ((z ⟨b, h⟩ + (b : ℕ) + e - n - s : ℤ) : ℝ) := by exact_mod_cast this
    rw [this]; push_cast; ring
  refine ⟨-e + p, e - p - s - 1, ?_, ?_, by omega, ν, ?_, ?_, ?_, ?_⟩
  · rw [← hce]; push_cast; rw [hpQ]; ring
  · rw [← hce]; push_cast; rw [hpQ, htQ]; ring
  · intro c d hcd
    have hcd' : (c : ℕ) ≤ d := hcd
    simp only [ν]
    split_ifs with h1 h2 h2
    all_goals first
      | exact Nat.zero_le _
      | exact le_rfl
      | omega
      | (apply Int.toNat_le_toNat
         have := hmono ⟨c, by omega⟩ ⟨d, by omega⟩ (Fin.mk_le_mk.2 hcd')
         try simp only at this
         omega)
  · intro b hb
    simp only [ν]
    rw [dif_neg (by omega)]
  · intro a
    have e1 := hν (Fin.castLE (by omega) a) a.2
    rw [GlobalTheory.LastStepParam.lowK_allPos, e1, hz a]
    simp only [Fin.val_castLE, Fin.eta]
    push_cast
    linarith [hpR]
  · intro b
    rw [GlobalTheory.LastStepParam.lowK_allPos, hshape b]
    by_cases hb : (b : ℕ) < n
    · rw [dif_pos hb, hz, hν b hb]
      push_cast
      linarith [hpR, htR]
    · have h0 : ν b = 0 := by simp only [ν]; rw [dif_neg hb]
      rw [dif_neg hb, h0, Nat.cast_sub (by omega)]
      push_cast
      linarith [hpR, htR]
end GlobalTheory.ColParam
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.Chain GlobalTheory.CompactHowe Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (j : ℕ) (hj : j < D.R.m) (τ : D.what₂.Tau) (n N : ℕ) (lam : Fin n → ℝ) (ε : Fin n → Bool) (lam' : Fin N → ℝ) (ε' : Fin N → Bool), Formalism.L2.Theta.IsEnum (GlobalTheory.Grid.parXp D j τ) lam ε → Formalism.L2.Theta.IsEnum (GlobalTheory.Grid.parXp D (j + 1) τ) lam' ε' → ε = Formalism.MainNotions.S.allPos n ∧ ε' = Formalism.MainNotions.S.allPos N ∧ ∃ x₁ x₃ : ℤ, (x₁ : ℚ) = -(D.hc τ).e ⟨j, hj⟩ + (n : ℚ) / 2 ∧ (x₃ : ℚ) = -((N : ℚ) / 2 + -(D.hc τ).e ⟨j, hj⟩) ∧ ∃ (hn : n ≤ N) (ν : Fin N → ℕ), Antitone ν ∧ (∀ b : Fin N, n ≤ (b : ℕ) → ν b = 0) ∧ (∀ a, Formalism.QuantumDeterminants.lowK (Formalism.MainNotions.S.allPos n) lam a = -(x₃ : ℝ) + ν (Fin.castLE hn a)) ∧ ∀ b, Formalism.QuantumDeterminants.lowK (Formalism.MainNotions.S.allPos N) lam' b = (x₁ : ℝ) + ν b := by
  first | exact @GlobalTheory.ColParam.colPar | exact GlobalTheory.ColParam.colPar | (intros; apply GlobalTheory.ColParam.colPar <;> assumption)
