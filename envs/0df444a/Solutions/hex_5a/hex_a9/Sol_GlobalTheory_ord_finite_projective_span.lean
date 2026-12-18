-- Prove2me | solution 1 for GlobalTheory.ord_finite_projective_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T03:21:33.178805+00:00
-- url     : https://prove2.me/submissions/109dcbc5-6db3-41a8-b148-90934f616581

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_e0.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFunctionDenominatorStatement
import Definitions.hex_38.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionPrechartStatement
import Definitions.hex_d3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPrechartGroupStatement
import Definitions.hex_de.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDenominatorFiniteAlgebra
import Definitions.hex_de.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPrechartPointsSeparateStatement
import Definitions.hex_66.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfLocallyFiniteFreeLocalizationsStatement
import Definitions.hex_2f.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFiniteSemiabelianOverAlgClosedStatement
import Definitions.hex_e6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionChartSpreadsToFiniteFreeStatement
import Definitions.hex_81.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionOrderFiniteProjective
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_97.hex_9d.Thm_GlobalTheory_PowGrp_powers
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_c2.hex_25.Thm_GlobalTheory_ShFam_Pad_HTBound_Rep_map_mul
import Theorems.hex_53.hex_4b.Thm_GlobalTheory_T_exists_torsion_prechart
import Theorems.hex_6f.hex_d0.Thm_GlobalTheory_T_finite_of_locally_finite_free_localizations
import Theorems.hex_04.hex_8b.Thm_GlobalTheory_T_torsion_chart_spreads_to_finite_free
import Theorems.hex_57.hex_27.Thm_GlobalTheory_T_torsion_finite_semiabelian_over_alg_closed
import Theorems.hex_5d.hex_06.Thm_GlobalTheory_T_torsion_function_denominator
import Theorems.hex_89.hex_5f.Thm_GlobalTheory_T_torsion_prechart_group
import Theorems.hex_8f.hex_d1.Thm_GlobalTheory_T_torsion_prechart_points_separate
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e5.hex_1b.Thm_GlobalTheory_exists_element_eval_eq_const_mul_of_finite_points
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
theorem _root_.solution : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [IsAlgClosed K] [CharZero K] [Algebra R K] [IsFractionRing R K] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (N : ℕ), N ≠ 0 → Module.Finite R (ord G N K) ∧ Module.Projective R (ord G N K) ∧ ∀ f : Tors G N K → K, ∃ r : R, r ≠ 0 ∧ r • f ∈ ord G N K := by
  intro R K _ _ _ _ _ _ _ _ G _ _ hG N hN
  classical
  have hloc : ∀ q : PrimeSpectrum R, ∃ r : R, r ∉ q.asIdeal ∧ ∃ (F : Type) (_ : AddCommGroup F)
      (_ : Module R F) (_ : Module (Localization.Away r) F) (_ : IsScalarTower R (Localization.Away r) F)
      (_ : Module.Finite (Localization.Away r) F) (_ : Module.Free (Localization.Away r) F)
      (ϕ : ord G N K →ₗ[R] F), IsLocalizedModule (Submonoid.powers r) ϕ := fun q => by
    obtain ⟨c⟩ := GlobalTheory.T.exists_torsion_prechart R K G hG N hN q
    exact ⟨c.r, c.hr, GlobalTheory.T.torsion_chart_spreads_to_finite_free R K G hG N hN q c (GlobalTheory.T.torsion_prechart_group R K G hG N hN q c)⟩
  refine ⟨(GlobalTheory.T.finite_of_locally_finite_free_localizations R (ord G N K) hloc).1, (GlobalTheory.T.finite_of_locally_finite_free_localizations R (ord G N K) hloc).2, ?_⟩
  intro f
  haveI := GlobalTheory.T.torsion_finite_semiabelian_over_alg_closed R K G hG N hN
  haveI : Fintype (Tors G N K) := Fintype.ofFinite _
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum R) := inferInstance
  obtain ⟨c⟩ := GlobalTheory.T.exists_torsion_prechart R K G hG N hN q
  have hgrp := GlobalTheory.T.torsion_prechart_group R K G hG N hN q c
  have hr0 : c.r ≠ 0 := fun h => c.hr (h ▸ q.asIdeal.zero_mem)
  haveI : Finite (c.C →ₐ[R] K) := (GlobalTheory.T.torsion_prechart_points_separate R K G hG N hN q c).1
  choose rs as hrs has using fun s : Tors G N K =>
    GlobalTheory.exists_element_eval_eq_const_mul_of_finite_points R K c.C (fun ψ => f (s * torsMap ψ c.j))
  have hr : (∏ s, rs s) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => hrs s
  obtain ⟨k, hk⟩ := GlobalTheory.T.torsion_function_denominator R K G hG N hN q c hgrp ((∏ s, rs s) • f) (fun s =>
    ⟨(∏ t ∈ Finset.univ.erase s, rs t) • as s, fun ψ => by
      rw [map_smul, Pi.smul_apply, Algebra.smul_def, Algebra.smul_def, has, ← _root_.mul_assoc, ← map_mul,
        Finset.prod_erase_mul _ _ (Finset.mem_univ s)]⟩)
  exact ⟨c.r ^ k * ∏ s, rs s, mul_ne_zero (pow_ne_zero _ hr0) hr, by rw [mul_smul]; exact hk⟩
end GlobalTheory
