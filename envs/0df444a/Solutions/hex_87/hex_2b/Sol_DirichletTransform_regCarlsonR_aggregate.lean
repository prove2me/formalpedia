-- Prove2me | solution 1 for DirichletTransform.regCarlsonR_aggregate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:38:10.817983+00:00
-- url     : https://prove2.me/submissions/ae8a4801-928d-47e1-8684-aeafa50ca952

module
public import Definitions.hex_6f.hex_28.Def_Dirichlet_Average_Aggregation
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Definitions.hex_3e.hex_4b.Def_Carlson_S
public import Definitions.hex_d4.hex_f8.Def_Carlson_Aggregation
public import Theorems.hex_f4.hex_58.Thm_DirichletTransform_ContDiffNearStdSimplex_continuousOn
public import Theorems.hex_9b.hex_b2.Thm_DirichletTransform_IsRegCarlsonContinuation_aggregate
public import Theorems.hex_fa.hex_41.Thm_DirichletTransform_analyticOnNhd_regCarlsonR
public import Theorems.hex_36.hex_ed.Thm_DirichletTransform_continuous_carlsonAffineForm
public import Theorems.hex_94.hex_cc.Thm_DirichletTransform_regCarlsonDirichletAverage_pow


set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
namespace DirichletTransform
theorem _root_.solution {q : ι → κ} (hq : Function.Surjective q)
    (n : ℕ) (z : κ → ℂ) (b : ι → ℂ) :
    regCarlsonR n (z ∘ q) b = regCarlsonR n z (stdSimplexAggregate q b) := by
  have h (w : ι → ℂ) : IsRegCarlsonContinuation (fun x => x ^ n) w (regCarlsonR n w) :=
    ⟨analyticOnNhd_regCarlsonR n w, fun _ hb => (regCarlsonDirichletAverage_pow n w hb).symm⟩
  have h' : IsRegCarlsonContinuation (fun x => x ^ n) z (regCarlsonR n z) :=
    ⟨analyticOnNhd_regCarlsonR n z, fun _ hb => (regCarlsonDirichletAverage_pow n z hb).symm⟩
  exact (h (z ∘ q)).aggregate hq h'
    ((continuous_carlsonAffineForm z).pow n).continuousOn b
end DirichletTransform
