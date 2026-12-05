-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.period_lattice_fibre_and_conj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:33:26.546533+00:00
-- url     : https://prove2.me/submissions/677ae1a4-eaca-4e2a-bee1-16f0f6168045

import Mathlib
import Definitions.hex_17.hex_bd.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUniqueLeftBasisCoordsAdicCompletion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_96.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsOver
import Definitions.hex_c8.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FibreLatticeBaseChangeConjStatement
import Definitions.hex_cd.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyPeriodRiemannLatticeStatement
import Definitions.hex_7e.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsRiemannLatticeOfPeriodStatement
import Definitions.hex_fc.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodRiemannLatticeFibre
import Theorems.hex_eb.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_PeriodConj_conj_rt_iff
import Theorems.hex_e4.hex_d7.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_PeriodConj_finrank_eigSp_conj
import Theorems.hex_0f.hex_29.Thm_GlobalTheory_T_exists_riemann_lattice_of_period
import Theorems.hex_cc.hex_e6.Thm_GlobalTheory_T_family_period_riemann_lattice
import Theorems.hex_4f.hex_d0.Thm_GlobalTheory_T_fibre_lattice_base_change_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.NineStatements GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.FamEx
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.FamEx
open PeriodConj
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Tor.Level H) (Xo : Moduli D l) (σ : KA l →+* ℂ) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (FU : FamilyUnif Xo σ ty) (i : Fin FU.n) (P : (FU.Di i).La →+ (Fin g → ℂ)), IsTypeFn H D.p D.q ty → IsPeriod (FU.Di i) ty P → (∃ R : RiemLat E g (FU.Di i).La, R.form = (FU.Di i).EF ∧ FibreLat Xo.univ.t (FU.u i P) R ∧ ∀ s : E →+* ℂ, Module.finrank ℂ (eigSp R.B (s.comp (algebraMap (𝓞 E) E))) = if s (H.rt : E) = H.rt0 then D.p else D.q) ∧ (∃ R : RiemLat E g (FU.Di i).La, R.form = -(FU.Di i).EF ∧ FibreLat Xo.univ.t (spMap (starRingEnd ℂ) ≫ FU.u i P) R ∧ ∀ s : E →+* ℂ, Module.finrank ℂ (eigSp R.B (s.comp (algebraMap (𝓞 E) E))) = if s (H.rt : E) = H.rt0 then D.q else D.p) := by
  intro E _ _ _ H D l Xo σ g ty FU i P hty hP
  have hty' : IsTypeFn H (FU.Di i).p (FU.Di i).q ty := by
    rw [(FU.sig i).1, (FU.sig i).2]; exact hty
  obtain ⟨R, hRP, hRf, -, hrk⟩ := GlobalTheory.T.exists_riemann_lattice_of_period E H (FU.Di i) g ty P hty' hP
  have hF : FibreLat Xo.univ.t (FU.u i P) R :=
    GlobalTheory.T.family_period_riemann_lattice E H D l Xo σ g ty FU i R P 1 hP hRf (by simp) (fun x => by simp [hRP]) Empty
      (fun e => e.elim) (fun e => e.elim) (fun e => e.elim)
  refine ⟨⟨R, hRf, hF, fun s => ?_⟩, ⟨conjLat R, ?_, ?_, fun s => ?_⟩⟩
  · rw [hrk s, (FU.sig i).1, (FU.sig i).2]
  · show -R.form = _
    rw [hRf]
  · exact (GlobalTheory.T.fibre_lattice_base_change_conj E H Xo.X Xo.X Xo.univ.t Xo.univ.t (𝟙 _) g _ R (conjLat R) (FU.u i P)).2
      (fun _ => rfl) rfl (fun _ _ => rfl) hF
  · have h1 : Module.finrank ℂ (eigSp (conjLat R).B (s.comp (algebraMap (𝓞 E) E))) =
        Module.finrank ℂ (eigSp R.B (((starRingEnd ℂ).comp s).comp (algebraMap (𝓞 E) E))) :=
      finrank_eigSp_conj R.B (s.comp (algebraMap (𝓞 E) E))
    rw [h1, hrk, (FU.sig i).1, (FU.sig i).2]
    by_cases h : s (H.rt : E) = H.rt0
    · rw [if_pos h, if_neg (fun h' => (conj_rt_iff H s).1 h' h)]
    · rw [if_neg h, if_pos ((conj_rt_iff H s).2 h)]
