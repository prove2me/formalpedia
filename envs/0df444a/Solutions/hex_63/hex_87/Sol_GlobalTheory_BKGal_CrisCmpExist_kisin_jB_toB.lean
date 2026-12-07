-- Prove2me | solution 1 for GlobalTheory.BKGal.CrisCmpExist.kisin_jB_toB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:23:02.14496+00:00
-- url     : https://prove2.me/submissions/edd3d2de-396b-422f-af6b-c16623d08a3f

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_85.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinLatticeExponentsAinfComparisonStatement
import Definitions.hex_c9.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerSubOneAinfPropertiesCompatibleRootsStatement
import Definitions.hex_4f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBcrisComparisonKisinLattice
import Theorems.hex_55.hex_86.Thm_GlobalTheory_BKGal_CrisCmpExist_twincl_smul
import Theorems.hex_92.hex_ea.Thm_GlobalTheory_BKGal_CrisCmpExist_twincl_injective
import Theorems.hex_2b.hex_4c.Thm_P2M_GlobalTheory_BKGal_CrisCmpExist_inclL_smul__01a26a1a7e63
import Theorems.hex_a1.hex_b2.Thm_GlobalTheory_BKGal_CrisCmpExist_zz_spec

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
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.CrisCmpExist
variable {l : ℕ} [Fact l.Prime] {a e : ℕ} [NeZero a] [NeZero e]
  {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  {t : Wq l a →ₐ[ℤ_[l]] O} {ϖ : PiSys l e} {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Type} [Group G] [TopologicalSpace G]
  {P : PhiMod O K l e a ι} {T : LocLat G ℚ_[l] K O}
variable {I : Ident t ϖ P T} {m n : OA l O}
namespace GlobalTheory.BKGal.CrisCmpExist
theorem _root_.solution (hm : ∀ v ∈ LA t ϖ P, ∃ z : TW (OA l O) T, I.j (inclO l O m • v) = TWincl (inclO l O) T z)
    (c : ι → OA l O) (z : TW (OA l O) T)
    (hz : I.j (inclO l O m • inclL t ϖ P c) = TWincl (inclO l O) T z) :
    crisComparisonLToBcrisTensorMap hm (fun i => toB l O (c i)) = TWincl (toB l O) T z := by
  have hz' : z = ∑ i, c i • zz hm i := by
    apply twincl_injective (T := T) (inclO l O) inclO_injective
    rw [← hz, map_sum]
    have hc : inclL t ϖ P c = ∑ i, inclO l O (c i) • inclL t ϖ P (Pi.single i 1) := by
      conv_lhs => rw [pi_eq_sum_univ' c]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => inclL_smul' _ _
    rw [hc, Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [twincl_smul, ← zz_spec hm i, smul_comm, LinearEquiv.map_smul]
  rw [hz', map_sum, crisComparisonLToBcrisTensorMap, Module.Basis.constr_apply_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [twincl_smul, Pi.basisFun_equivFun]
  rfl
end GlobalTheory.BKGal.CrisCmpExist
