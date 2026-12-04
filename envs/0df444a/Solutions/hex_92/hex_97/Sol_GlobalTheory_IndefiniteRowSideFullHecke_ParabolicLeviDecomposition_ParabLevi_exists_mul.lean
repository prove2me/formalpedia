-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition.ParabLevi.exists_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:18:17.963393+00:00
-- url     : https://prove2.me/submissions/ab1e3991-782e-4346-9a71-2107f33e594f

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_b6.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ParabolicLeviDecomposition
import Theorems.hex_95.hex_7a.Thm_GlobalTheory_SmGL_exists_levi_mul_unip


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.SmGL GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.SplitWeil Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped NNReal
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition
open GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition.ParabLevi
variable {k : Type} [Field k] {r : ℕ} (P : ParabLevi k r)
namespace GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition.ParabLevi
theorem _root_.solution {q : GL (Fin r) k} (hq : q ∈ P.Q) : ∃ m ∈ P.M, ∃ n ∈ P.N, q = m * n := by
  obtain ⟨u, hu, e⟩ := exists_levi_mul_unip k P.e ⟨P.coord q, hq⟩
  have hc : ∀ y, P.coord (P.g * y * P.g⁻¹) = y := fun y => by rw [coord_apply]; group
  refine ⟨P.g * leviEmb k P.e (leviProj k P.e ⟨P.coord q, hq⟩) * P.g⁻¹, ⟨_, (hc _).symm⟩, P.g * u * P.g⁻¹,
    show P.coord _ ∈ unipRad k P.e from (hc u).symm ▸ hu, ?_⟩
  calc q = P.g * P.coord q * P.g⁻¹ := by rw [coord_apply]; group
    _ = P.g * (leviEmb k P.e (leviProj k P.e ⟨P.coord q, hq⟩) * u) * P.g⁻¹ := congrArg (P.g * · * P.g⁻¹) e
    _ = _ := by group
end GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition.ParabLevi
