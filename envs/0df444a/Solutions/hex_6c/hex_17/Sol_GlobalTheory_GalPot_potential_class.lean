-- Prove2me | solution 1 for GlobalTheory.GalPot.potential_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:51:59.449072+00:00
-- url     : https://prove2.me/submissions/bba0d809-f60f-47e5-b107-7817fdc30137

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_10.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotentialPhiSub
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLogAExtends
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KisinInfGaloisActsThroughDescentDatumStatement
import Definitions.hex_b1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinBcrisComparisonFrobeniusNaturalityStatement
import Definitions.hex_8e.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinMuPowSmulFrobeniusMemAinfStatement
import Definitions.hex_c9.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerSubOneAinfPropertiesCompatibleRootsStatement
import Definitions.hex_f1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyMemRangeOfInvariantVectorStatement
import Definitions.hex_a6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisDecompTameCoverActionStatement
import Definitions.hex_e8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorOneInjectiveStatement
import Definitions.hex_26.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HorizEqXiRedStatement
import Definitions.hex_61.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimePowSmulMemLocalLatticeStatement
import Definitions.hex_bf.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusPotentialCocycleClass
import Theorems.hex_cf.hex_23.Thm_GlobalTheory_GalPot_isCrisVal_add
import Theorems.hex_ce.hex_8d.Thm_GlobalTheory_GalPot_isPotential_add
import Theorems.hex_ea.hex_ed.Thm_GlobalTheory_GalPot_isPotential_nsmul
import Theorems.hex_96.hex_03.Thm_GlobalTheory_GalPot_isCobOf_pow
import Theorems.hex_f4.hex_c9.Thm_GlobalTheory_GalPot_sub_mem_B1T
import Theorems.hex_bd.hex_9d.Thm_GlobalTheory_GalPot_exists_isCrisVal
import Theorems.hex_0b.hex_fb.Thm_GlobalTheory_GalPot_fix_of_horiz
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_09.hex_40.Thm_Formalism_InvariantFactorPaths_G7_WModel_complete
import Theorems.hex_d8.hex_45.Thm_GlobalTheory_BKGal_UnitModel_isCrisVal_unique
import Theorems.hex_63.hex_c4.Thm_GlobalTheory_BKGal_UnitModel_isPotential_phi_sub
import Theorems.hex_33.hex_74.Thm_GlobalTheory_BKReal_Ident_exists_phiW_sub
import Theorems.hex_3c.hex_9a.Thm_GlobalTheory_BK_Descent_mem_Yl_iff
import Theorems.hex_25.hex_df.Thm_GlobalTheory_PrincipalCompletion_complete
import Theorems.hex_b9.hex_ba.Thm_GlobalTheory_Prism_Realises_finite
import Theorems.hex_8f.hex_1b.Thm_GlobalTheory_T_breuilKisin_bcris_comparison_frobenius_naturality
import Theorems.hex_68.hex_d8.Thm_GlobalTheory_T_monodromy_mem_range_of_invariant_vector
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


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
open GlobalTheory GlobalTheory.GalPot
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {e : ℕ} [NeZero e]
  {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  {t : Wq l a →ₐ[ℤ_[l]] O} {ϖ : PiSys l e}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Type} [Group G] [TopologicalSpace G]
variable [TameDescentExponentData K l e a] {s : G →* GQ l} {η H : ℕ} {D : BKDat O K l e a ι η H} {T : LocLat G ℚ_[l] K O}
namespace GlobalTheory.GalPot
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (O K : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] [TameDescentExponentData K l e a] (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e) (ι : Type) [Fintype ι] [DecidableEq ι] (η H : ℕ) (D : BKDat O K l e a ι η H) (T : LocLat (Gl l) ℚ_[l] K O) (R : GalDat t ϖ (sQ l) D T), (∀ y ∈ D.Y, ∃ b, R.IsPotential y b) ∧ (∀ y c c', R.ClassOf y c → R.ClassOf y c' → c - c' ∈ latticeCoboundaries T.L) ∧ (∀ y c (k : ℕ), R.ClassOf y c → R.ClassOf ((l : K) ^ k • y) ((l : K) ^ k • c)) ∧ ∀ y c, ∀ m ∈ D.Minv, R.ClassOf y c → R.ClassOf (y + (D.phi m - m)) c := by
  intro l _ a e _ _ O K _ _ _ _ _ _ _ _ _ _ t ϖ ι _ _ η H D T R
  haveI : FiniteDimensional ℚ_[l] K := TameDescentExponentData.finite (K := K) (l := l) (e := e) (a := a)
  haveI : CompleteSpace K := FiniteDimensional.complete ℚ_[l] K
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hyY
    have hy : y ∈ ME D.toPhiMod := BKDat.mem_invE_of_mem_Y hyY
    obtain ⟨m₀, hm₀⟩ := R.I.exists_phiW_sub (toW t ϖ D.toPhiMod ⟨y, hy⟩)
    have hYl : y ∈ D.Yl := D.desc.mem_Yl_iff.2 ⟨0, by rw [pow_zero, one_smul]; exact hyY⟩
    obtain ⟨⟨σ, hσ, hinv, hconn, -⟩, -⟩ := GlobalTheory.T.monodromy_mem_range_of_invariant_vector O K l e a ι η H D y hYl
    obtain ⟨b₀, hb₀⟩ := exists_isCrisVal R hyY hy m₀ hm₀
    exact ⟨_, hy, m₀, ⟨σ, hσ⟩, b₀, hm₀, hinv, hconn, hb₀, rfl⟩
  · rintro y c c' ⟨b, ⟨hy, m₀, σ, b₀, h1, h2, h3, h4, h5⟩, hc⟩ ⟨b', ⟨hy', m₀', σ', b₀', h1', h2', h3', h4', h5'⟩, hc'⟩
    have hT : m₀ - m₀' ∈ Treal t ϖ D.toPhiMod := by
      rw [mem_Treal, map_sub]
      exact sub_eq_sub_iff_sub_eq_sub.1 (h1.trans h1'.symm)
    obtain ⟨x, hx⟩ : m₀ - m₀' ∈ LinearMap.range R.I.ofT := by rw [R.I.range_ofT]; exact hT
    have hphi : phiW t ϖ D.toPhiMod m₀' + R.I.ofT x = phiW t ϖ D.toPhiMod m₀ := by
      rw [hx, ← mem_Treal.1 hT, map_sub]
      abel
    have hof := ((GlobalTheory.T.breuilKisin_bcris_comparison_frobenius_naturality l a e O K t ϖ ι D.toPhiMod T R.I).2 R.jB R.cmp).2.2.2.1 x
    have hsum := isCrisVal_add h4' hof
    rw [hphi] at hsum
    have hb₀ : b₀ = b₀' + (1 : OB l O) ⊗ₜ[O] x := UnitModel.isCrisVal_unique t ϖ h4 hsum
    refine sub_mem_B1T x hc hc' (fix_of_horiz R (σ - σ') (sub_mem h2 h2') ?_) ?_
    · show D.conn (σ.1 - σ'.1) = 0
      rw [map_sub, h3, h3', sub_self]
    · rw [h5, h5', hb₀, map_sub, map_sub]
      abel
  · rintro y c k ⟨b, hb, hc⟩
    refine ⟨(l ^ k : ℕ) • b, ?_, isCobOf_pow hc k⟩
    have := isPotential_nsmul R hb (l ^ k)
    rwa [← Nat.cast_smul_eq_nsmul K, Nat.cast_pow] at this
  · rintro y c m hm ⟨b, hb, hc⟩
    exact ⟨b + 0, isPotential_add R hb (UnitModel.isPotential_phi_sub t ϖ R hm), by rwa [add_zero]⟩
end GlobalTheory.GalPot
