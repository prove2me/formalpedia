-- Prove2me | solution 1 for PaperI.paperI_main
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:02:04.015127+00:00
-- url     : https://prove2.me/submissions/a0245b6e-bd6d-4ddf-8573-02d3985af1eb

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_e9.hex_0a.Thm_PaperI_Split_q_le_card
public import Theorems.hex_f3.hex_80.Thm_PaperI_Split_b1_le_card
public import Theorems.hex_da.hex_f6.Thm_PaperI_Split_n_eq
public import Theorems.hex_e7.hex_a1.Thm_PaperI_Split_edgeCount_eq
public import Theorems.hex_ba.hex_ba.Thm_PaperI_Split_Mcov_lower
public import Theorems.hex_4f.hex_78.Thm_PaperI_Split_nu3star_ge_Vcom
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
attribute [local simp] ErdosPaperI.FiniteLP.toE_apply



set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
namespace PaperI
theorem _root_.solution (G : Split) :
    G.Phi ≤ (G.n : ℝ) ^ 2 / 6 + (G.n : ℝ) := by
  have h1 := G.nu3star_ge_Vcom
  have h2 := G.Mcov_lower
  have h3 := G.edgeCount_eq
  have hq  : (G.q : ℝ)  ≤ (Fintype.card G.ι : ℝ) := by exact_mod_cast G.q_le_card
  have hb1 : (G.b1 : ℝ) ≤ (Fintype.card G.ι : ℝ) := by exact_mod_cast G.b1_le_card
  have hn  : (G.n : ℝ)  = (G.p : ℝ) + (Fintype.card G.ι : ℝ) := by exact_mod_cast G.n_eq
  have hp0 : (0 : ℝ) ≤ (G.p : ℝ) := by positivity
  have hq0 : (0 : ℝ) ≤ (G.q : ℝ) := by positivity
  -- ℝ-value of R(p,q)
  have hRq : ((Rq (G.p : ℚ) (G.q : ℚ) : ℚ) : ℝ)
      = (2 * (G.p : ℝ) ^ 2 - 2 * (G.p : ℝ) * (G.q : ℝ) - (G.q : ℝ) ^ 2) / 12 := by
    simp only [Rq]; push_cast; ring
  -- C(p,2) = p(p-1)/2 in ℝ
  have hchoose : (Nat.choose G.p 2 : ℝ) = (G.p : ℝ) * ((G.p : ℝ) - 1) / 2 := by
    rw [Nat.cast_choose_two]
  -- deficit chain (pure linear in the opaque atoms ν₃*, M, |E|, C(p,2), R):
  have hPhi : G.Phi ≤ (Nat.choose G.p 2 : ℝ) + (G.b1 : ℝ)
      - 2 * (((Rq (G.p : ℚ) (G.q : ℚ) : ℚ) : ℝ) - (G.p : ℝ) / 2) := by
    have hd : G.Phi = (G.edgeCount : ℝ) - 2 * G.nu3star := rfl
    linarith [h1, h2, h3, hd]
  -- arithmetic close
  rw [hchoose, hRq] at hPhi
  rw [hn]
  have hcq : (0 : ℝ) ≤ (Fintype.card G.ι : ℝ) - (G.q : ℝ) := sub_nonneg.mpr hq
  have hcb : (0 : ℝ) ≤ (Fintype.card G.ι : ℝ) - (G.b1 : ℝ) := sub_nonneg.mpr hb1
  nlinarith [hPhi, hcq, hcb, hp0, hq0,
    mul_nonneg hcq (by positivity : (0 : ℝ) ≤ 2 * (G.p : ℝ) + (G.q : ℝ) + (Fintype.card G.ι : ℝ))]
end PaperI
