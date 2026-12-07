-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphTheta.InertTorus.intInd_unifE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:19:04.473663+00:00
-- url     : https://prove2.me/submissions/8d787ba4-4891-470e-9a2b-f2de65488c9a

import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
import Definitions.hex_d9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusEntryLeMRow
import Definitions.hex_ae.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrdEqZeroOfModulusEqOne
import Definitions.hex_de.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulIntInd
import Definitions.hex_a1.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticExtensionUniformizerValuation
import Theorems.hex_58.hex_2b.Thm_GlobalTheory_CompanionTheory_SphTheta_InertTorus_unif_ne_zero
import Theorems.hex_7c.hex_25.Thm_GlobalTheory_CompanionTheory_SphTheta_InertTorus_ord_unif_zpow
import Theorems.hex_86.hex_79.Thm_GlobalTheory_CompanionTheory_SphTheta_InertTorus_coe_unifE
import Theorems.hex_7b.hex_c9.Thm_GlobalTheory_CompanionTheory_NormGauss_intInd_of_mem
import Theorems.hex_7a.hex_6d.Thm_GlobalTheory_CompanionTheory_NormGauss_intInd_of_not_mem
import Theorems.hex_cb.hex_8f.Thm_GlobalTheory_CompanionTheory_NormGauss_mem_int_iff_ord
import Theorems.hex_d4.hex_52.Thm_GlobalTheory_CompanionTheory_NormGauss_ord_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.InertTorus
open GlobalTheory.CompanionTheory.NormGauss
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E]
namespace GlobalTheory.CompanionTheory.SphTheta.InertTorus
theorem _root_.solution (h1 : ord (algebraMap F E (unifUnit F : F)) = 1) (m D : ℤ) :
    (intInd (((unifE F E m : Eˣ) : E) * algebraMap F E ((GLnLocal.uniformizer F : F) ^ D)⁻¹) : ℂ) =
      if D ≤ m then 1 else 0 := by
  have he : ((unifE F E m : Eˣ) : E) * algebraMap F E ((GLnLocal.uniformizer F : F) ^ D)⁻¹ =
      algebraMap F E ((GLnLocal.uniformizer F : F) ^ (m - D)) := by
    rw [coe_unifE, ← map_mul, zpow_sub₀ unif_ne_zero, div_eq_mul_inv]
  have hne : algebraMap F E ((GLnLocal.uniformizer F : F) ^ (m - D)) ≠ 0 := by
    exact (map_ne_zero _).2 (zpow_ne_zero _ unif_ne_zero)
  rw [he]
  have hiff := mem_int_iff_ord hne
  rw [ord_map h1, ord_unif_zpow] at hiff
  split_ifs with h
  · exact intInd_of_mem (hiff.2 (by omega))
  · exact intInd_of_not_mem (fun hm => h (by have := hiff.1 hm; omega))
end GlobalTheory.CompanionTheory.SphTheta.InertTorus
