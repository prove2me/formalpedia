-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.IndEq.apply_mem_locP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:22:02.374623+00:00
-- url     : https://prove2.me/submissions/65cf934a-c8e3-439d-bf56-6fc3886a18e2

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_a4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAlgOfFinite
import Definitions.hex_75.hex_38.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShape
import Definitions.hex_a1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRational
import Definitions.hex_d7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GmapToAddSubgroup
import Theorems.hex_a9.hex_b9.Thm_GlobalTheory_Mem_Col2_IndEq_apply_mem_gmap
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT GlobalTheory.Mem.Col2.JetEx GlobalTheory.MomT.ThShape
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.IndEq
variable {E : Type} [Field E] [NumberField E] {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
namespace GlobalTheory.Mem.Col2.IndEq
theorem _root_.solution (φ : W ≃ₗ[E] W) (M : Submodule (𝓞 E) W) (Q : HeightOneSpectrum (𝓞 E)) (x : W) :
    φ x ∈ localization₂ Q.asIdeal (gmap φ M) ↔ x ∈ localization₂ Q.asIdeal M := by
  refine exists_congr fun s => and_congr_right fun _ => ?_
  rw [← apply_mem_gmap φ M, ← algebraMap_smul E s x, map_smul, algebraMap_smul]
end GlobalTheory.Mem.Col2.IndEq
