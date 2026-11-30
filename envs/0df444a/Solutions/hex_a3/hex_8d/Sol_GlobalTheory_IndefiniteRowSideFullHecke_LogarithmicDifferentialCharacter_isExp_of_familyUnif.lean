-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.LogarithmicDifferentialCharacter.isExp_of_familyUnif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:07:28.023139+00:00
-- url     : https://prove2.me/submissions/23a0ed9e-2d8e-4387-8e1e-5fc3481cbe97

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_f9.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LinePeriodExponential
import Theorems.hex_0e.hex_83.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LogarithmicDifferentialCharacter_isHolTo_comp
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CM
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LogarithmicDifferentialCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : Host E}
namespace GlobalTheory.IndefiniteRowSideFullHecke.LogarithmicDifferentialCharacter
theorem _root_.solution {D : Datum H} {l : Level H} {Xo : Moduli D l} {σ : KA l →+* ℂ} {g : ℕ}
    {ty : Fin g → (E →+* ℂ)} (FU : FamilyUnif Xo σ ty) (i : Fin FU.n) {Pe : (FU.Di i).La →+ (Fin g → ℂ)}
    (hP : IsPeriod (FU.Di i) ty Pe) : IsExp Xo.univ.t (FU.u i Pe) (FU.Di i) ty Pe (FU.ex i Pe) := by
  have h₀ : IsHolPeriods (FU.Di i) ty (Set.univ : Set (Fin 0 → ℂ)) (fun _ => Pe) :=
    ⟨fun _ _ => hP, fun _ => differentiableOn_const _⟩
  have h₁ := (FU.hol i 0 Set.univ (fun _ => Pe) isOpen_univ h₀).2
  have hc : Differentiable ℂ fun z : Fin g → ℂ => ((0 : Fin 0 → ℂ), z) := by fun_prop
  have h₂ := isHolTo_comp hc (B := Set.univ ×ˢ Set.univ) (fun _ => Set.mk_mem_prod trivial trivial) h₁
  refine ⟨hP, FU.ex_add i Pe hP, FU.ex_onto i Pe hP, FU.ex_ker i Pe hP, FU.ex_lin i Pe hP, ?_, ?_⟩
  · simpa only [] using h₂
  · exact FU.ex_weil i Pe hP
end GlobalTheory.IndefiniteRowSideFullHecke.LogarithmicDifferentialCharacter
