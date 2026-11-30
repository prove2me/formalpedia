-- Prove2me | solution 1 for GlobalTheory.MaxCusp.span_latZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:46:12.064771+00:00
-- url     : https://prove2.me/submissions/b16c51c5-a681-4c25-a3f5-25494faafc34

import Mathlib
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Definitions.hex_b2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsHermOfMemLZ
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis
import Theorems.hex_32.hex_5b.Thm_GlobalTheory_MaxCusp_sum_hermSingle
import Theorems.hex_ef.hex_c3.Thm_GlobalTheory_MaxCusp_span_emb_int
import Theorems.hex_76.hex_3a.Thm_P2M_ReciprocityTheory_ChartRestriction_G_FD_FixedPointImaginarySpan_cc_mul___129c75c726f6
import Theorems.hex_aa.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientLattice_cc_cE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Module ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ} (X : Data E r)
open FourierCoefficientLattice
namespace GlobalTheory.MaxCusp
theorem _root_.solution {g : ℕ} (hg : 0 < g) :
    Submodule.span ℝ (latZ X d g : Set (hermSub X.Ψ d)) = ⊤ := by
  set Sp := Submodule.span ℝ (latZ X d g : Set (hermSub X.Ψ d))
  have hcr := cr_pos (E := E) g hg
  have key : ∀ (i0 k0 : Fin d) (z : X.Ψ → ℂ), hermSingle i0 k0 z ∈ Sp := by
    intro i0 k0 z
    have hz : z ∈ Submodule.span ℝ {z : X.Ψ → ℂ | ∃ γ : E, IsIntegral ℤ γ ∧
      z = fun τ => τ.1 γ} := by rw [span_emb_int]; trivial
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨γ, hγ, rfl⟩ := hx
      rw [← Sp.smul_mem_iff hcr.ne']
      refine Submodule.subset_span ⟨fun i k => cE g * ((if i = i0 ∧ k = k0 then γ else 0) +
        (if k = i0 ∧ i = k0 then cc γ else 0)), fun i k => ?_, fun i k => ⟨_, ?_, rfl⟩, ?_⟩
      · simp only [FixedPointImaginarySpan.cc_mul'', cc_cE, RealEmbeddingCharacters.cc_add', apply_ite cc,
          RealEmbeddingCharacters.cc_zero', RealEmbeddingCharacters.cc_cc', add_comm]
      · refine IsIntegral.add ?_ ?_ <;> split_ifs
        exacts [hγ, isIntegral_zero, isIntegral_cc hγ, isIntegral_zero]
      · funext τ i k
        simp only [hermSingle, embH, Submodule.coe_smul, Pi.smul_apply, LinearMap.coe_mk,
          AddHom.coe_mk, Complex.real_smul, map_mul, emb_cE, map_add, apply_ite τ.1, map_zero,
          emb_cc]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Sp.add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact Sp.smul_mem c hx
  refine eq_top_iff.2 fun b _ => ?_
  rw [sum_hermSingle b]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ => key _ _ _
end GlobalTheory.MaxCusp
