-- Prove2me | solution 1 for GlobalTheory.RegularRing.subCrys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:30:36.990737+00:00
-- url     : https://prove2.me/submissions/f88aa6db-328b-4abc-93ed-330f93c108b9

import Mathlib
import Definitions.hex_63.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismTensorEquiv
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_ee.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndepOnOfFixed
import Definitions.hex_c1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismOfRegular
import Theorems.hex_94.hex_fc.Thm_GlobalTheory_RegularRing_finite_le
import Theorems.hex_f2.hex_3c.Thm_GlobalTheory_RegularRing_left_exact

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
theorem _root_.solution (hf : FracInv PD) : SubCrys PD LL := by
  intro V _ _ _ _ _ ρ V' _ _ _ _ _ ρ' f he hi h
  have hst : ∀ g, LinearMap.range f ≤ (LinearMap.range f).comap (ρ g) := by
    rintro g _ ⟨v, rfl⟩
    exact ⟨ρ' g v, he g v⟩
  have hq : IsEquivariant ρ (ρ.quotient (LinearMap.range f) hst) (LinearMap.range f).mkQ := fun g v => rfl
  obtain ⟨h1, h2⟩ := left_exact PD he hq hi (LinearMap.exact_map_mkQ_range f)
    (LinearMap.range f).mkQ_surjective
  obtain ⟨a1, a2⟩ := finite_le PD hf ρ'
  obtain ⟨b1, b2⟩ := finite_le PD hf ρ
  obtain ⟨c1, c2⟩ := finite_le PD hf (ρ.quotient (LinearMap.range f) hst)
  have h3 := (DcrisMap PD hq).finrank_range_add_finrank_ker
  rw [h2.linearMap_ker_eq, LinearMap.finrank_range_of_inj h1] at h3
  have h4 := (LinearMap.range (DcrisMap PD hq)).finrank_le
  have h5 := (LinearMap.range f).finrank_quotient_add_finrank
  rw [LinearMap.finrank_range_of_inj hi] at h5
  unfold IsCrys at h ⊢
  rw [← h5, mul_add] at h
  omega
end GlobalTheory.RegularRing
