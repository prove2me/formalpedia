-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cut_log_continuous_principal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:33:47.533431+00:00
-- url     : https://prove2.me/submissions/cc8d33ad-77f1-4606-96b8-92d3705190b5

module
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Definitions.hex_1b.hex_98.Def_UnitaryProducts_PaperProof_SpectralProofSteps
public import Definitions.hex_c3.hex_23.Def_UnitaryProducts_PaperProof_PrincipalLog
public import Definitions.hex_94.hex_4d.Def_UnitaryProducts_Prose_WalkBandTransfer
public import Definitions.hex_29.hex_4d.Def_UnitaryProducts_PaperProof_WalkBandGap
public import Definitions.hex_8f.hex_b6.Def_UnitaryProducts_PaperProof_LemWalkBands
public import Theorems.hex_ea.hex_fb.Thm_UnitaryProducts_PaperProof_cut_log_eq_principal
public import Theorems.hex_41.hex_e2.Thm_UnitaryProducts_isStarNormal_evol_one


set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "K" => Icc (0 : ℝ) 1
namespace UnitaryProducts.PaperProof
theorem _root_.solution (W G : ℝ → 𝕄) (α : ℝ → ℝ)
    (hW : ContinuousOn W K) (ha : ContinuousOn α K)
    (hG : ∀ s ∈ K, (G s).IsHermitian)
    (he : ∀ s ∈ K, evol (G s) 1 = W s)
    (hopen : ∀ s ∈ K, ∀ x ∈ spectrum ℝ (G s), x ∈ Ioo (α s) (α s + 2 * π)) :
    ContinuousOn G K := by
  let V := fun s ↦ Complex.exp (I * ((α s + π : ℝ) : ℂ)) • W s
  have hc : ContinuousOn (fun s ↦ ((α s + π : ℝ) : ℂ)) K :=
    Complex.continuous_ofReal.comp_continuousOn (ha.add continuousOn_const)
  have hV : ContinuousOn V K :=
    (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hc)).smul hW
  have hcut (s : ℝ) (hs : s ∈ K) := (cut_log_eq_principal (hG s hs) (he s hs) (hopen s hs)).1
  have hnormal (s : ℝ) (hs : s ∈ K) : IsStarNormal (V s) := by
    letI : IsStarNormal (W s) := (he s hs) ▸ isStarNormal_evol_one (hG s hs)
    exact IsStarNormal.smul _ _
  have hlog : ContinuousOn (fun s ↦ cfc Complex.log (V s)) K := by
    apply ContinuousOn.cfc_of_mem_nhdsSet (s := Complex.slitPlane) Complex.log _ hV hnormal
      (fun z hz ↦ (continuousAt_clog hz).continuousWithinAt)
    · apply Complex.isOpen_slitPlane.mem_nhdsSet.mpr
      intro z hz
      obtain ⟨s, hs, hz⟩ := Set.mem_iUnion₂.mp hz
      exact hcut s hs hz
  apply (hc.smul (continuousOn_const (c := (1 : 𝕄))) |>.add (hlog.const_smul I)).congr
  intro s hs
  exact (cut_log_eq_principal (hG s hs) (he s hs) (hopen s hs)).2
end UnitaryProducts.PaperProof
