-- Prove2me | solution 1 for GlobalTheory.GoodLatt.dpcris_ann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:24:50.952406+00:00
-- url     : https://prove2.me/submissions/b322174b-4c2f-4512-8749-b9bc5186f45a

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_3f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaCharactersPowersOfOmegaStatement
import Definitions.hex_1f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineOfInertiaTrivialOnCrystallinePeriodsStatement
import Definitions.hex_f7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentiallyCrystallineModuleEqCrystallineRestric
import Definitions.hex_45.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InerDecomp
import Definitions.hex_b3.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobStableInertiaThrough
import Definitions.hex_da.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaQlLeInertiaOfFiniteExtensionStatement
import Definitions.hex_66.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaConjMemStatement
import Definitions.hex_4a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobInvMulMemInerStatement
import Definitions.hex_53.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTameFieldGoodLatticePotentiallyCrystalline
import Theorems.hex_ef.hex_02.Thm_GlobalTheory_BK_Raises_eq_zero
import Theorems.hex_9a.hex_2b.Thm_GlobalTheory_inertialEig_mem_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.GoodLatt
variable {G : Type} {i1 : Group G} {Qp K₀ K K₀' K' : Type} {i2 : Field Qp} {i3 : Field K₀} {i4 : Field K}
    {i5 : Field K₀'} {i6 : Field K'}
    {i7 : Algebra Qp K₀} {i8 : Algebra Qp K} {i9 : Algebra K₀ K} {i10 : IsScalarTower Qp K₀ K}
    {i11 : Algebra Qp K₀'} {i12 : Algebra Qp K'} {i13 : Algebra K₀' K'} {i14 : IsScalarTower Qp K₀' K'}
    {B BdR : Type} {i15 : CommRing B} {i16 : CommRing BdR} {i17 : Algebra Qp B} {i18 : Algebra K₀ B} {i19 : IsScalarTower Qp K₀ B}
    {i20 : Algebra K₀' B} {i21 : IsScalarTower Qp K₀' B}
    {i22 : Algebra Qp BdR} {i23 : Algebra K₀ BdR} {i24 : Algebra K BdR} {i25 : IsScalarTower Qp K BdR}
    {i26 : IsScalarTower K₀ K BdR} {i27 : IsScalarTower Qp K₀ BdR}
    {i28 : Algebra K₀' BdR} {i29 : Algebra K' BdR} {i30 : IsScalarTower Qp K' BdR}
    {i31 : IsScalarTower K₀' K' BdR} {i32 : IsScalarTower Qp K₀' BdR}
    (PC : PotCrysData G Qp K₀ K K₀' K' B BdR)
    {LL : Type} {i33 : Field LL} {i34 : Algebra Qp LL}
    {V : Type} {i35 : AddCommGroup V} {i36 : Module LL V} {i37 : Module Qp V} {i38 : IsScalarTower Qp LL V}
namespace GlobalTheory.GoodLatt
theorem _root_.solution (ρ : Representation LL G V) (Sig : Finset (PC.Iner →* LLˣ))
    (hT : PC.InertiaThrough ρ Sig) (g : PC.Iner) (p : Polynomial LL)
    (hp : ∀ χ ∈ Sig, p.IsRoot ((χ g : LLˣ) : LL)) :
    ∀ x ∈ PC.Dpcris ρ, Polynomial.aeval (actVB PC.PD ρ (g : G)) p x = 0 := by
  intro x hx
  rw [hT.2.2] at hx
  have hle : (⨆ a ∈ Sig, PC.Eig ρ PC.Iner a) ≤
      LinearMap.ker (Polynomial.aeval (actVB PC.PD ρ (g : G)) p) := by
    refine iSup₂_le fun χ hχ y hy => ?_
    rw [LinearMap.mem_ker]
    have hy' := ((GlobalTheory.inertialEig_mem_iff PC ρ PC.Iner χ y).1 hy).2 g
    by_cases hy0 : y = 0
    · rw [hy0, map_zero]
    · have hev : Module.End.HasEigenvector (actVB PC.PD ρ (g : G)) ((χ g : LLˣ) : LL) y :=
        Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 hy', hy0⟩
      rw [Module.End.aeval_apply_of_hasEigenvector hev, (hp χ hχ).eq_zero, zero_smul]
  exact hle hx
end GlobalTheory.GoodLatt
