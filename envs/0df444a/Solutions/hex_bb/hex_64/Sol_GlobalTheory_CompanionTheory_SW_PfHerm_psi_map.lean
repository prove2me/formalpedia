-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.PfHerm.psi_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:17:30.911361+00:00
-- url     : https://prove2.me/submissions/a08697a2-7313-4a72-a6df-fec701858b7a

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_df.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LinearChangeEulerProductStatement
import Definitions.hex_e1.hex_c0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianMatrixEulerProduct
import Theorems.hex_a9.hex_39.Thm_GlobalTheory_CompanionTheory_SW_PfHerm_phi_tmul
import Theorems.hex_3d.hex_9c.Thm_GlobalTheory_CompanionTheory_SW_PfHerm_phi_sig
import Theorems.hex_80.hex_a0.Thm_GlobalTheory_CompanionTheory_SW_PfHerm_offE_map
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.PfHerm
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable (R : Type) [CommRing R] [Algebra F R]
variable {d n : ℕ}
namespace GlobalTheory.CompanionTheory.SW.PfHerm
theorem _root_.solution (σ : E →ₐ[F] E) (b : Module.Basis (Fin d) F E) (x : Idx n d → F) :
    (psi F σ b x).map (phi R) = psi R σ b (fun i => algebraMap F R (x i)) := by
  ext a c
  rw [Matrix.map_apply]
  rcases lt_trichotomy a c with h | h | h
  · rw [psi_lt F σ b _ h, psi_lt R σ b _ h, offE_map]
  · subst h
    rw [psi_eq, psi_eq, phi_tmul]
  · rw [psi_gt F σ b _ h, psi_gt R σ b _ h, phi_sig, offE_map]
end GlobalTheory.CompanionTheory.SW.PfHerm
