-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Core.Scale.isOpen_denSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:52:40.626858+00:00
-- url     : https://prove2.me/submissions/9525219b-cb37-4bbe-89a3-ead84df5b6fb

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_bc.hex_c2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureScaling
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_9c.hex_0d.Thm_GlobalTheory_T_mem_Oh_iff_and_nat_mul_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.Scale
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SW.Core.Scale
theorem _root_.solution (b : F) : IsOpen (denSub b : Set (A F)) := by
  obtain ⟨-, -, -, -, hOo, -⟩ := GlobalTheory.T.mem_Oh_iff_and_nat_mul_properties F
  have hc : Continuous (fun x : A F => algebraMap F (A F) b * x) :=
    continuous_const.mul continuous_id
  have h2 : IsOpen ((fun x : A F => algebraMap F (A F) b * x) ⁻¹' Oh F) := hOo.preimage hc
  have h3 := hOo.inter h2
  have h4 : (denSub b : Set (A F)) = Oh F ∩ ((fun x : A F => algebraMap F (A F) b * x) ⁻¹' Oh F) :=
    Set.ext fun x => Iff.rfl
  rw [h4]
  exact h3
end GlobalTheory.CompanionTheory.SW.Core.Scale
