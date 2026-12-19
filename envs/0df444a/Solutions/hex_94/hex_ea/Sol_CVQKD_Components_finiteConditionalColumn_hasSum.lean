-- Prove2me | solution 1 for CVQKD.Components.finiteConditionalColumn_hasSum
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:40:23.419126+00:00
-- url     : https://prove2.me/submissions/0d6699b8-99e8-43a0-a09a-282cd73f4bd0

import Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
import Definitions.hex_ae.hex_33.Def_CVQKD_Components_FiniteColumnProducts
import Definitions.hex_50.hex_b2.Def_CVQKD_Components_FiniteCopyBobNormalization
import Definitions.hex_da.hex_6f.Def_CVQKD_Components_FiniteCopyCoherent
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_1a.hex_30.Def_CVQKD_Components_OneCopyConditionalSpectrum
import Definitions.hex_c0.hex_48.Def_CVQKD_Components_OneCopyUnconditionalSpectrum
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_49.hex_bb.Def_CVQKD_Components_RetainedDensity
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_fc.hex_b2.Thm_CVQKD_Components_bobConditional_entry_finiteProduct
import Theorems.hex_26.hex_d5.Thm_CVQKD_Components_hermitian_eq_of_occupationEntries
import Theorems.hex_19.hex_a9.Thm_CVQKD_Components_oneCopyEveColumn_hasSum
import Theorems.hex_d6.hex_29.Thm_CVQKD_Components_oneCopyEveColumn_norm_sq
import Theorems.hex_b8.hex_0e.Thm_CVQKD_Components_productColumnOperator_entry
import Theorems.hex_c5.hex_c8.Thm_CVQKD_Components_productColumnOperator_hasSum

noncomputable section

section
/-! Both literal actual finite-copy spectral resolutions. The actual
coefficient bridges precede the positive trace-norm column-series transport. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

private theorem oneCopyEveColumn_norm_hasSum (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) :
    HasSum (fun k => ‖oneCopyEveColumn Λ y k‖ ^ 2) 1 := by
  simp only [oneCopyEveColumn_norm_sq Λ hΛ]
  exact thermalWeight_hasSum (conditionalRatio_nonneg Λ hΛ) (conditionalRatio_lt_one Λ hΛ)
end CVQKD.Components
end

/-! Both literal actual finite-copy spectral resolutions. The actual
coefficient bridges precede the positive trace-norm column-series transport. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem solution (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    HasSum (fun k => rankOneHermitian (finiteConditionalColumn n Λ y k)) (bobConditional n Λ y) := by
  let v : Fin n → ℕ → CanonicalCopy 1 := fun i => oneCopyEveColumn Λ (recordCopy n y i)
  have hv (i : Fin n) : HasSum (fun k => ‖v i k‖ ^ 2) 1 :=
    oneCopyEveColumn_norm_hasSum Λ hΛ (recordCopy n y i)
  have hs (i : Fin n) : HasSum (fun k => rankOneHermitian (v i k)) (bobConditional 1 Λ (recordCopy n y i)) :=
    oneCopyEveColumn_hasSum Λ hΛ (recordCopy n y i)
  have he : productColumnOperator n v = bobConditional n Λ y := by
    apply hermitian_eq_of_occupationEntries
    intro a b
    rw [productColumnOperator_entry n v (fun i => bobConditional 1 Λ (recordCopy n y i)) hv hs a b,
      bobConditional_entry_finiteProduct n hn Λ hΛ y a b]
  rw [← he]
  exact productColumnOperator_hasSum n v hv
