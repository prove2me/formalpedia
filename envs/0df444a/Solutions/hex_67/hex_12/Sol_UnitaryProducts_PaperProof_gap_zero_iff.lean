-- Prove2me | solution 1 for UnitaryProducts.PaperProof.gap_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:16:52.024214+00:00
-- url     : https://prove2.me/submissions/be323db2-4a60-4725-9788-73bd95aa5c70

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_9c.hex_25.Def_UnitaryProducts_PaperProof_GapAdapted

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Real Set Matrix MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin (d + 1)) (𝕜 := ℂ)
namespace UnitaryProducts.PaperProof
theorem _root_.solution {f : ℝ → ℝ} {g : ℝ} (hg : 0 < g)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hsep : ∀ x ∈ Icc (0 : ℝ) 1, f x = 0 ∨ g ≤ f x)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    f x = 0 ↔ f y = 0 := by
  suffices h : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      f x = 0 → f y = 0 by
    exact ⟨h x hx y hy, h y hy x hx⟩
  intro a ha b hb hfa
  rcases hsep b hb with hfb | hfb
  · exact hfb
  · have hmid : g / 2 ∈ Icc (f a) (f b) := by constructor <;> linarith
    obtain ⟨z, hz, hzg⟩ := (convex_Icc (0 : ℝ) 1).isPreconnected.intermediate_value
      ha hb hf hmid
    rcases hsep z hz with heq | hge <;> linarith
end UnitaryProducts.PaperProof
