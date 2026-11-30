-- Prove2me | solution 1 for PositivityTheory.PfBern.Unit.biInv_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:57:50.806629+00:00
-- url     : https://prove2.me/submissions/989e02a0-4d0b-48c0-bc73-85a6e8506b42

import Mathlib
import Definitions.hex_88.hex_bb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_UnitaryKirillovModel_FormTrace
import Definitions.hex_ed.hex_68.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_UnitaryKirillovModel_FormTraceEq
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic GroundTheory.Automorphic.HeckeAlgebra GroundTheory.Automorphic.ContragredientTranspose
  GroundTheory.Automorphic.Whittaker MeasureTheory
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.Unit
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V} (hρ : IsAdmissible ρ)
  {B₀ : Sesq V} (hpos : ∀ v, v ≠ 0 → 0 < (B₀ v v).re)
namespace PositivityTheory.PfBern.Unit
theorem _root_.solution (g : G) {K : Subgroup G} {f : G → ℂ} (hf : BiInv K f) : BiInv (conjSub g K) (conjFn g f) := by
  intro k hk x
  have hk' := mem_conjSub.1 hk
  constructor
  · show f (g⁻¹ * (k * x) * g) = f (g⁻¹ * x * g)
    have := (hf _ hk' (g⁻¹ * x * g)).1
    rw [← this]; congr 1; group
  · show f (g⁻¹ * (x * k) * g) = f (g⁻¹ * x * g)
    have := (hf _ hk' (g⁻¹ * x * g)).2
    rw [← this]; congr 1; group
end PositivityTheory.PfBern.Unit
