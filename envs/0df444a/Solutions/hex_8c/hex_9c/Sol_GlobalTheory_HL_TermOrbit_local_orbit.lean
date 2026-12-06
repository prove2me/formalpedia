-- Prove2me | solution 1 for GlobalTheory.HL.TermOrbit.local_orbit
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:59:56.985825+00:00
-- url     : https://prove2.me/submissions/475a656b-bcd0-458e-96ca-bb67e0e7ff5d

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_15.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDatumEquivariantFlagIsometriesStatement
import Definitions.hex_f0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsOrbitsHeightsAmplitudesInCoordinatesStatement
import Definitions.hex_ce.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometryStatement
import Definitions.hex_f3.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesStabilizerActsOnTerms
import Definitions.hex_40.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanToZero
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_3e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalDatumOfTermInMovedLatticeOrbit
import Theorems.hex_ac.hex_ed.Thm_GlobalTheory_HL_TermOrbit_UT_comp
import Theorems.hex_d6.hex_44.Thm_GlobalTheory_HL_TermOrbit_conjH_apply
import Theorems.hex_1c.hex_38.Thm_GlobalTheory_HL_TermOrbit_conj_mem_N
import Theorems.hex_72.hex_10.Thm_GlobalTheory_HL_TermOrbit_datOf_St
import Theorems.hex_9b.hex_f0.Thm_GlobalTheory_HL_TermOrbit_mem_Fl_map
import Theorems.hex_29.hex_70.Thm_GlobalTheory_HL_TermOrbit_ut_N
import Theorems.hex_de.hex_20.Thm_GlobalTheory_T_hermitian_lattice_datum_equivariant_flag_isometries
import Theorems.hex_47.hex_a1.Thm_GlobalTheory_T_terms_orbits_heights_amplitudes_in_coordinates
import Theorems.hex_c9.hex_7f.Thm_P2M_GlobalTheory_HL_TermOrbit_conj_mem_N__bfc02541c150
import Theorems.hex_aa.hex_84.Thm_P2M_GlobalTheory_HL_TermOrbit_ut_N__e22ce8bbc84d
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.TermOrbit
open Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
  {P : LocNG.FPair H r} {S : Frames M.L r k}
theorem solution (hM : M.OK) (c : WCoord P S) {d d' : LocNG.Datum P} (hdd : LocNG.Datum.Rel d d')
    {t : Term V M r} (ht : LocNG.IsTermOver P d' t) (ψ0 : V ≃ₗ[E] V) (hu : LocNG.IsUnitary H ψ0)
    (hA : UT E ψ0 t.f P.A.f) (hB : UT E ψ0 t.f' P.B.f) (X : Submodule M.L.O S.V)
    (hX : conjH c.e ψ0 • c.lat t.abelian₂ = X) : ∃ h ∈ S.H0, h • c.dat d = S.datOf X := by
  haveI := hM.loc
  haveI := hM.char0
  have ht' := ht
  obtain ⟨-, -, ⟨nA, hnA, hfA, -⟩, ⟨nB, hnB, hfB, -⟩, -⟩ := ht'
  have hφ : ∀ v, conjH c.e ψ0 (c.e v) = c.e (ψ0 v) := conjH_apply _ _
  have hνA := conj_mem_N c hnA
  have hνB := conj_mem_N' c hnB
  have k1 : UT E ((conjH c.e nA).trans (conjH c.e ψ0)) S.f S.f := by
    intro b
    have hb : nA (P.A.f b) = t.f b := (congrFun hfA b).symm
    rw [LinearEquiv.trans_apply, c.f_eq b, conjH_apply, hφ, hb, ← map_sub,
      show S.f = fun a => c.e (P.A.f a) from funext c.f_eq]
    exact mem_Fl_map c.e (hA b)
  have k1' : UT E ((conjH c.e nB).trans (conjH c.e ψ0)) S.f' S.f' := by
    intro b
    have hb : nB (P.B.f b) = t.f' b := (congrFun hfB b).symm
    rw [LinearEquiv.trans_apply, c.f'_eq b, conjH_apply, hφ, hb, ← map_sub,
      show S.f' = fun a => c.e (P.B.f a) from funext c.f'_eq]
    exact mem_Fl_map c.e (hB b)
  have k2 : UT E (conjH c.e nA).symm S.f S.f := ut_N S (S.N.inv_mem hνA)
  have k2' : UT E (conjH c.e nB).symm S.f' S.f' := ut_N' S (S.N'.inv_mem hνB)
  have hf1 : ∀ b : Fin (r + 1), conjH c.e ψ0 (S.f b) - S.f b ∈ S.spanTo S.f b := by
    intro b
    have h := UT.comp _ k2 k1 b
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at h
    exact h
  have hf2 : ∀ b : Fin (r + 1), conjH c.e ψ0 (S.f' b) - S.f' b ∈ S.spanTo S.f' b := by
    intro b
    have h := UT.comp _ k2' k1' b
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at h
    exact h
  have hiso : conjH c.e ψ0 ∈ isomG M.L S.Hm := by
    intro x y
    obtain ⟨x, rfl⟩ := c.e.surjective x
    obtain ⟨y, rfl⟩ := c.e.surjective y
    show S.h (conjH c.e ψ0 (c.e x)) (conjH c.e ψ0 (c.e y)) = S.h (c.e x) (c.e y)
    rw [hφ, hφ, c.h_eq, c.h_eq, hu]
  have DO := GlobalTheory.T.hermitian_lattice_datum_equivariant_flag_isometries M.L r k S
  obtain ⟨s, hs, h, hh, hsh⟩ := DO.2.2.2.2 _ hiso hf1 hf2
  have W := GlobalTheory.T.terms_orbits_heights_amplitudes_in_coordinates M hM H r k P S c
  obtain ⟨h1, hh1, hd⟩ := (W.2.1 d d').1 hdd
  have hterm := (W.1 d' t ht).1
  have hM' := DO.1 _ _ hterm
  refine ⟨h * h1, S.H0.mul_mem hh hh1, ?_⟩
  rw [← hX, hsh, mul_smul s h, datOf_St S hs, DO.2.1 h hh, ← hM', ← hd, mul_smul h h1]
