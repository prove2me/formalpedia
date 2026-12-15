-- Prove2me | solution 1 for WolfAreaLaw.thermal_area_law
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T03:57:13.913109+00:00
-- url     : https://prove2.me/submissions/def0abde-8633-4d86-8c58-a951a4bb18a8

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_6b.hex_a0.Def_WolfAreaLaw_thermalState
import Definitions.hex_a9.hex_ec.Def_WolfAreaLaw_mutualInfo
import Definitions.hex_a0.hex_a1.Def_WolfAreaLaw_freeEnergy
import Theorems.hex_3b.hex_e3.Thm_WolfAreaLaw_freeEnergy_le_product_marginals
import Theorems.hex_87.hex_f7.Thm_WolfAreaLaw_entropy_kronecker
import Theorems.hex_52.hex_fc.Thm_WolfAreaLaw_local_expectations_eq
import Theorems.hex_6d.hex_e9.Thm_WolfAreaLaw_thermalState_isDensityMatrix
import Theorems.hex_dc.hex_a5.Thm_PartialTraceState_trace_traceRight
import Theorems.hex_3e.hex_ab.Thm_PartialTraceState_trace_traceLeft
import Theorems.hex_bb.hex_44.Thm_PartialTraceState_posSemidef_traceRight
import Theorems.hex_e0.hex_e4.Thm_PartialTraceState_posSemidef_traceLeft

open scoped Kronecker ComplexOrder Matrix
open QAlgorithms

/-- Entropy of the zero operator: `cfc f 0 = algebraMap _ _ (f 0)` and `0 * log 0 = 0`. -/
theorem entropy_zero_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] :
    WolfAreaLaw.entropy (0 : Matrix ι ι ℂ) = 0 := by
  simp [WolfAreaLaw.entropy]

/-- Entropy on a zero-dimensional space: every trace over an empty index set is `0`. -/
theorem entropy_of_isEmpty {ι : Type*} [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    (M : Matrix ι ι ℂ) : WolfAreaLaw.entropy M = 0 := by
  simp [WolfAreaLaw.entropy, Matrix.trace, Finset.univ_eq_empty]

theorem trace_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (M : Matrix ι ι ℂ) :
    M.trace = 0 := by
  simp [Matrix.trace, Finset.univ_eq_empty]

theorem solution {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (HA : Matrix A A ℂ) (HB : Matrix B B ℂ) (Hd : Matrix (A × B) (A × B) ℂ)
    (hHA : HA.IsHermitian) (hHB : HB.IsHermitian) (hHd : Hd.IsHermitian) (β : ℝ) (hβ : 0 < β) :
    let ρ := WolfAreaLaw.thermalState β (HA ⊗ₖ (1 : Matrix B B ℂ) + (1 : Matrix A A ℂ) ⊗ₖ HB + Hd)
    WolfAreaLaw.mutualInfo ρ ≤
      β * (Hd * (QAlgorithms.traceRight ρ ⊗ₖ QAlgorithms.traceLeft ρ - ρ)).trace.re := by
  intro ρ
  set H := HA ⊗ₖ (1 : Matrix B B ℂ) + (1 : Matrix A A ℂ) ⊗ₖ HB + Hd with hHdef
  set σ := QAlgorithms.traceRight ρ ⊗ₖ QAlgorithms.traceLeft ρ with hσdef
  rcases isEmpty_or_nonempty A with hA | hA
  · -- `A` empty: the composite system is zero dimensional and `Tr_A ρ = 0`.
    haveI := hA
    have h1 : WolfAreaLaw.entropy (QAlgorithms.traceRight ρ) = 0 := entropy_of_isEmpty _
    have h2 : QAlgorithms.traceLeft ρ = 0 := by
      ext b b'
      simp [QAlgorithms.traceLeft, Finset.univ_eq_empty]
    have h3 : WolfAreaLaw.entropy ρ = 0 := entropy_of_isEmpty _
    have h4 : (Hd * (σ - ρ)).trace = 0 := trace_of_isEmpty _
    simp only [WolfAreaLaw.mutualInfo, h1, h2, h3, h4, entropy_zero_matrix, Complex.zero_re]
    norm_num
  · rcases isEmpty_or_nonempty B with hB | hB
    · -- `B` empty: the composite system is zero dimensional and `Tr_B ρ = 0`.
      haveI := hB
      have h1 : QAlgorithms.traceRight ρ = 0 := by
        ext j k
        simp [QAlgorithms.traceRight, Finset.univ_eq_empty]
      have h2 : WolfAreaLaw.entropy (QAlgorithms.traceLeft ρ) = 0 := entropy_of_isEmpty _
      have h3 : WolfAreaLaw.entropy ρ = 0 := entropy_of_isEmpty _
      have h4 : (Hd * (σ - ρ)).trace = 0 := trace_of_isEmpty _
      simp only [WolfAreaLaw.mutualInfo, h1, h2, h3, h4, entropy_zero_matrix, Complex.zero_re]
      norm_num
    · -- Main case.
      have hH : H.IsHermitian := by
        rw [hHdef]
        refine Matrix.IsHermitian.add (Matrix.IsHermitian.add ?_ ?_) hHd
        · show (HA ⊗ₖ (1 : Matrix B B ℂ))ᴴ = HA ⊗ₖ (1 : Matrix B B ℂ)
          rw [Matrix.conjTranspose_kronecker, hHA.eq, Matrix.conjTranspose_one]
        · show ((1 : Matrix A A ℂ) ⊗ₖ HB)ᴴ = (1 : Matrix A A ℂ) ⊗ₖ HB
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hHB.eq]
      have hρ : QAlgorithms.IsDensityMatrix ρ :=
        WolfAreaLaw.thermalState_isDensityMatrix H hH β
      -- The marginals are states.
      have hρA : QAlgorithms.IsDensityMatrix (QAlgorithms.traceRight ρ) :=
        ⟨PartialTraceState.posSemidef_traceRight hρ.1,
          by rw [PartialTraceState.trace_traceRight, hρ.2]⟩
      have hρB : QAlgorithms.IsDensityMatrix (QAlgorithms.traceLeft ρ) :=
        ⟨PartialTraceState.posSemidef_traceLeft hρ.1,
          by rw [PartialTraceState.trace_traceLeft, hρ.2]⟩
      -- (1) Gibbs: the thermal state beats the product of its marginals.
      have hF : WolfAreaLaw.freeEnergy β H ρ ≤ WolfAreaLaw.freeEnergy β H σ :=
        WolfAreaLaw.freeEnergy_le_product_marginals HA HB Hd hHA hHB hHd β hβ
      -- (2) Entropy is additive on the product of the marginals.
      have hS : WolfAreaLaw.entropy σ
          = WolfAreaLaw.entropy (QAlgorithms.traceRight ρ)
            + WolfAreaLaw.entropy (QAlgorithms.traceLeft ρ) :=
        WolfAreaLaw.entropy_kronecker _ _ hρA hρB
      -- (3) The local terms have equal expectations in `ρ` and in `σ`.
      obtain ⟨hl1, hl2⟩ := WolfAreaLaw.local_expectations_eq ρ hρ.2 HA HB
      -- (4) Hence only the boundary term survives in the energy difference.
      have hsplit : (H * σ).trace - (H * ρ).trace = (Hd * (σ - ρ)).trace := by
        rw [hHdef, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
          Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
          Matrix.mul_sub, Matrix.trace_sub, hl1, hl2]
        ring
      have hre : (H * σ).trace.re - (H * ρ).trace.re = (Hd * (σ - ρ)).trace.re := by
        rw [← Complex.sub_re, hsplit]
      -- (5) Assemble: divide out `1/β` from the free-energy inequality.
      simp only [WolfAreaLaw.freeEnergy] at hF
      have key : (WolfAreaLaw.entropy σ - WolfAreaLaw.entropy ρ) / β
          ≤ (H * σ).trace.re - (H * ρ).trace.re := by
        rw [sub_div]; linarith [hF]
      rw [div_le_iff₀ hβ] at key
      simp only [WolfAreaLaw.mutualInfo, ← hS, ← hre]
      nlinarith [key, hβ]
