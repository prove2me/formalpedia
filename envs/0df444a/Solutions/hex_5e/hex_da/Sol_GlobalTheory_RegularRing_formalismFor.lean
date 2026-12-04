-- Prove2me | solution 1 for GlobalTheory.RegularRing.formalismFor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:57:23.242209+00:00
-- url     : https://prove2.me/submissions/3abcacd9-b864-47fb-8654-ca9acae06ca2

import Mathlib
import Definitions.hex_63.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismTensorEquiv
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_ee.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndepOnOfFixed
import Definitions.hex_c1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismOfRegular
import Theorems.hex_94.hex_fc.Thm_GlobalTheory_RegularRing_finite_le
import Theorems.hex_22.hex_4f.Thm_GlobalTheory_RegularRing_comparison_bijective
import Theorems.hex_8f.hex_7b.Thm_GlobalTheory_RegularRing_quotCrys
import Theorems.hex_66.hex_f7.Thm_GlobalTheory_RegularRing_sumCrys
import Theorems.hex_a4.hex_ec.Thm_GlobalTheory_RegularRing_tensorCrys
import Theorems.hex_28.hex_a8.Thm_GlobalTheory_RegularRing_dualCrys
import Theorems.hex_5f.hex_dc.Thm_GlobalTheory_RegularRing_subCrys
import Theorems.hex_d6.hex_5a.Thm_GlobalTheory_RegularRing_dcrisExact
import Theorems.hex_95.hex_63.Thm_GlobalTheory_RegularRing_letterDim
import Theorems.hex_e0.hex_47.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CrystallineSubrepresentation_invariantsEq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Module TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation GlobalTheory.FontCmp
open scoped Formalism.Per
open GlobalTheory GlobalTheory.RegularRing
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
variable {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    {V' : Type} [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']
variable [IsDomain B]
variable (LL) [FiniteDimensional Qp LL]
namespace GlobalTheory.RegularRing
theorem _root_.solution (hf : FracInv PD) (hu : LineUnit PD) : FormalismFor PD LL :=
  ⟨invariantsEq PD,
    ⟨fun _ _ _ _ _ _ ρ => (finite_le PD hf ρ).2, fun _ _ _ _ _ _ ρ => (finite_le PD hf ρ).1⟩,
    fun _ _ _ _ _ _ ρ h => comparison_bijective PD hf hu ρ h, subCrys PD LL hf, quotCrys PD LL hf hu,
    sumCrys PD LL hf hu, tensorCrys PD LL hf hu, dualCrys PD LL hf hu, dcrisExact PD LL hf,
    letterDim PD LL hf⟩
end GlobalTheory.RegularRing
