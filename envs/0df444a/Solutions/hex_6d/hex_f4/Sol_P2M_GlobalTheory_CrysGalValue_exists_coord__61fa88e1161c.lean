-- Prove2me | solution 1 for P2M_GlobalTheory_CrysGalValue_exists_coord__61fa88e1161c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:26:37.589175+00:00
-- url     : https://prove2.me/submissions/2a425390-223f-4efc-86e8-cdaae05016b1

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_aa.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinModuleBasisOfFCrystal
import Definitions.hex_57.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisMatrixEqCrystalChangeOfBasisValue
import Theorems.hex_e4.hex_4e.Thm_GlobalTheory_CrysGalValue_exists_coord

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
open GlobalTheory GlobalTheory.CrysGalValue
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {e : ℕ} [NeZero e]
  {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  {t : Wq l a →ₐ[ℤ_[l]] O} {ϖ : PiSys l e} {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Type} [Group G] [TopologicalSpace G] {P : PhiMod O K l e a ι} {T : LocLat G ℚ_[l] K O}
namespace GlobalTheory.CrysGalValue
theorem _root_.solution {A B M N O R S ι : Type} [CommRing A] [CommRing B] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module B N] {f : A →+* B} {u : M →ₛₗ[f] N} [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S] [DecidableEq ι] (h : SemiBC u) (π : R →ₐ[O] S) (hπ : Function.Injective π)
    (ν : B → R) (J : N →+ (ι → S)) (hJ : ∀ (b : B) y, J (b • y) = π (ν b) • J y)
    (h0 : ∀ x, ∃ c : ι → R, (fun k => π (c k)) = J (u x)) :
    ∃ κ : N →+ (ι → R), (∀ y, (fun k => π (κ y k)) = J y) ∧ (∀ (b : B) y, κ (b • y) = ν b • κ y) ∧
      (∀ (o : O) y z, J z = o • J y → κ z = o • κ y) ∧ ∀ j y, J y = Pi.single j 1 → κ y = Pi.single j 1 := by
  obtain ⟨κ, hκ⟩ := exists_coord h π.toRingHom hπ ν J hJ h0
  have hκ' : ∀ x k, π (κ x k) = J x k := fun x k => congrFun (hκ x) k
  refine ⟨κ, hκ, fun b y => funext fun k => hπ ?_, fun o y z h1 => funext fun k => hπ ?_,
    fun j y h1 => funext fun k => hπ ?_⟩
  · rw [hκ', hJ, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, hκ']
  · rw [hκ', h1, Pi.smul_apply, Pi.smul_apply, map_smul, hκ']
  · rw [hκ', h1, Pi.single_apply, Pi.single_apply, apply_ite π, map_one, map_zero]
end GlobalTheory.CrysGalValue
