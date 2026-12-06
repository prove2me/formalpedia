-- Prove2me | solution 1 for GlobalTheory.HL.TermOrbit.datum_in_orbit
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:31:10.64213+00:00
-- url     : https://prove2.me/submissions/45e082b4-a016-4226-bce8-3b1a2406377d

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
import Theorems.hex_83.hex_ce.Thm_Formalism_L2_SG_Pf_dcrel_symm
import Theorems.hex_42.hex_26.Thm_Formalism_L2_SG_Pf_isAutLam_iff
import Theorems.hex_1a.hex_82.Thm_Formalism_L2_SG_Pf_nlamPf_inv
import Theorems.hex_ac.hex_ed.Thm_GlobalTheory_HL_TermOrbit_UT_comp
import Theorems.hex_e8.hex_6a.Thm_GlobalTheory_HL_TermOrbit_UT_of_eq
import Theorems.hex_ce.hex_5e.Thm_GlobalTheory_HL_TermOrbit_UT_trans_id
import Theorems.hex_6c.hex_e3.Thm_GlobalTheory_HL_TermOrbit_dcrel_of_eqv
import Theorems.hex_53.hex_c9.Thm_GlobalTheory_HL_TermOrbit_lat_move_loc
import Theorems.hex_8c.hex_9c.Thm_GlobalTheory_HL_TermOrbit_local_orbit
import Theorems.hex_47.hex_e2.Thm_GlobalTheory_HL_TermOrbit_ut_frameAct
import Theorems.hex_5a.hex_14.Thm_GlobalTheory_HL_TermOrbit_ut_loc
import Theorems.hex_73.hex_46.Thm_GlobalTheory_HL_TermOrbit_ut_moves
import Theorems.hex_09.hex_b8.Thm_GlobalTheory_HL_TermOrbit_ut_nlam
import Theorems.hex_a0.hex_b6.Thm_GlobalTheory_T_rational_isometry_extends_local_isometry
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open scoped Classical BigOperators
namespace Formalism.L2.SG.TermLoc
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
end Formalism.L2.SG.TermLoc
end
end
section
noncomputable section
open scoped Classical BigOperators
namespace Formalism.L2.SG.TermLoc
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
end Formalism.L2.SG.TermLoc
end
end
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
open Formalism.L2.SG.Pf
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), Formalism.MainNotions.S.Cnt.Stand D u u' → 4 * D.R.rS + 7 ≤ D.R.k → ∀ (w : Point D.host.E (D.R.rS + 1)) (F00 : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F'0 : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (FP : ∀ p : PlF D, LocNG.FPair (locH (⟨Y.δ, Y.M, Y.agree⟩ : LocDat D) p) D.R.rS), ZhatOM (ZhatL F00 F'0) = ptMat w → Gval F00 F'0 ≠ 0 → (∀ p, AtBase (⟨Y.δ, Y.M, Y.agree⟩ : LocDat D) p F00 F'0 (Tu D u) (Tu D u') (FP p) ∧ (FP p).RelG (LocNG.theta (Y.M p))) → ∀ (G : GFrames (placesOf (⟨Y.δ, Y.M, Y.agree⟩ : LocDat D)) D.R.rS D.R.k) (c : GCoord (⟨Y.δ, Y.M, Y.agree⟩ : LocDat D) F00 F'0 FP G), ∀ (t₀ : TauC Y u u') (ρ : ((VS D).V ≃ₗ[D.host.E] (VS D).V)) (U U' : Formalism.L2.SG.PairVal.MatR D), MovesTo F00 F'0 (lf D (X.Fu u)) t₀.frame ρ U U' → ∀ (p : PlF D) (d : LocNG.Datum (FP p)), Over (FP p) d (locU (⟨Y.δ, Y.M, Y.agree⟩ : LocDat D) p t₀.toTerm.lam (lf D (X.Fu u)) (Quot.out t₀.toTerm.cls).1 (Tu D u) (Tu D u')) → ∀ δ : G.Dat, δ p = (c.c p).dat d → ∃ h ∈ (G.S p).H0, h • δ p = G.datOf (c.lat ρ t₀.lam) p := by
  intro D X Y u u' hSt hk w F00 F'0 FP hZ hG hAB G c t₀ ρ U U' hMv p d hOv δ hδ
  obtain ⟨gl, hgl, d', hdd', hTO⟩ := hOv
  have hOK : (Y.M p).OK := (Y.agree p).1
  haveI := hOK.loc
  haveI := hOK.char0
  have hTOc := hTO
  obtain ⟨-, -, ⟨nA, hnA, hfA, -⟩, ⟨nB, hnB, hfB, -⟩, -⟩ := hTO

  have hq : Relation.EqvGen (Formalism.L2.SG.TermDef.Rel t₀.lam (lf D (X.Fu u)) (Formalism.L2.SG.TermDef.PD D t₀.lam (lf D (X.Fu u)) u'))
      (Quot.out t₀.toTerm.cls) ⟨t₀.frame, t₀.rep.2.2.2.2⟩ := Quot.eqvGen_exact (Quot.out_eq _)
  obtain ⟨n, hn, m, hm, hfr, -⟩ := dcrel_symm _ _ (dcrel_of_eqv _ _ hq)

  have RA : UT D.host.E (ρ * n⁻¹) (frame (lf D (X.Fu u))) (frame F00) :=
    UT.comp ρ (ut_nlam (nlamPf_inv hn)) (ut_moves _ _ ρ U hMv.2.1 hMv.2.2.2.1)
  have hxi := admissibility_witness_unitriangular t₀.lam (lf D (X.Fu u)) (Quot.out t₀.toTerm.cls).1
  have hxi' := inv_unitri _ hxi.1 hxi.2
  have RB : UT D.host.E (ρ * n⁻¹)
      (frameAct (frame (Quot.out t₀.toTerm.cls).1) (admXi D t₀.lam (lf D (X.Fu u)) (Quot.out t₀.toTerm.cls).1)⁻¹)
      (frame F'0) := by
    have s1 := ut_frameAct (frame (Quot.out t₀.toTerm.cls).1) _ hxi'.1 hxi'.2
    have s2 : UT D.host.E ⇑(n⁻¹ : (VS D).V ≃ₗ[D.host.E] (VS D).V) (frame (Quot.out t₀.toTerm.cls).1) (fun a => m (frame t₀.frame a)) :=
      UT.of_eq fun b => by
        rw [show frame (Quot.out t₀.toTerm.cls).1 b = n (m (frame t₀.frame b)) from hfr b]; simp
    have s3 : UT D.host.E id (fun a => m (frame t₀.frame a)) (frame t₀.frame) := fun b => ut_nlam hm b
    have s4 := ut_moves _ _ ρ U' hMv.2.2.1 hMv.2.2.2.2
    exact UT.comp ρ (UT.trans_id (UT.comp n⁻¹ s1 s2) s3) s4
  have hγ : ρ * n⁻¹ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := Subgroup.mul_mem _ hMv.1 (nlamPf_inv hn).1.1
  obtain ⟨ρp, hρe, hρu, -, -, -⟩ := GlobalTheory.T.rational_isometry_extends_local_isometry D ⟨Y.δ, Y.M, Y.agree⟩ p (ρ * n⁻¹) hγ

  have UA : UT (D.s.atP p).Ep ρp
      (locU ⟨Y.δ, Y.M, Y.agree⟩ p t₀.toTerm.lam (lf D (X.Fu u)) (Quot.out t₀.toTerm.cls).1 (Tu D u) (Tu D u')).f
      (FP p).A.f := by
    rw [(hAB p).1.1]
    exact ut_loc ⟨Y.δ, Y.M, Y.agree⟩ p hρe RA
  have UB : UT (D.s.atP p).Ep ρp
      (locU ⟨Y.δ, Y.M, Y.agree⟩ p t₀.toTerm.lam (lf D (X.Fu u)) (Quot.out t₀.toTerm.cls).1 (Tu D u) (Tu D u')).f'
      (FP p).B.f := by
    rw [(hAB p).1.2.1]
    exact ut_loc ⟨Y.δ, Y.M, Y.agree⟩ p hρe RB
  have hA : UT (D.s.atP p).Ep (gl.symm.trans ρp)
      (move gl (locU ⟨Y.δ, Y.M, Y.agree⟩ p t₀.toTerm.lam (lf D (X.Fu u)) (Quot.out t₀.toTerm.cls).1 (Tu D u)
        (Tu D u'))).f (FP p).A.f := fun b => by
    show ρp (gl.symm (gl _)) - _ ∈ _
    rw [gl.symm_apply_apply]
    exact UA b
  have hB : UT (D.s.atP p).Ep (gl.symm.trans ρp)
      (move gl (locU ⟨Y.δ, Y.M, Y.agree⟩ p t₀.toTerm.lam (lf D (X.Fu u)) (Quot.out t₀.toTerm.cls).1 (Tu D u)
        (Tu D u'))).f' (FP p).B.f := fun b => by
    show ρp (gl.symm (gl _)) - _ ∈ _
    rw [gl.symm_apply_apply]
    exact UB b
  have hu : LocNG.IsUnitary (locH ⟨Y.δ, Y.M, Y.agree⟩ p) (gl.symm.trans ρp) := fun x y => by
    show (locH ⟨Y.δ, Y.M, Y.agree⟩ p).h (ρp (gl.symm x)) (ρp (gl.symm y)) = _
    rw [hρu, ← hgl (gl.symm x) (gl.symm y), gl.apply_symm_apply, gl.apply_symm_apply]

  have hn' : ∀ x, n x ∈ t₀.lam ↔ x ∈ t₀.lam := ((isAutLam_iff _ n).1 hn.1).2
  have hX1 := lat_move_loc ⟨Y.δ, Y.M, Y.agree⟩ p (c.c p) ρ n t₀.toTerm.lam hn' gl ρp hρe
  have hs : ((fun y => (c.c p).e (baseChange₂ D p (ρ y))) '' (t₀.lam : Set (VS D).V)) =
      (placesOf ⟨Y.δ, Y.M, Y.agree⟩).bc p '' ((c.lat ρ t₀.lam : Submodule (𝓞 D.host.E) G.V) : Set G.V) := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨c.e (ρ y), ⟨y, hy, rfl⟩, (c.compat p (ρ y)).symm⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, c.compat p (ρ y)⟩
  have hX2 : Submodule.span (Y.M p).L.O ((fun y => (c.c p).e (baseChange₂ D p (ρ y))) '' (t₀.lam : Set (VS D).V)) =
      (placesOf ⟨Y.δ, Y.M, Y.agree⟩).lat p (c.lat ρ t₀.lam) := by
    rw [hs]
    rfl
  rw [hδ]
  exact local_orbit hOK (c.c p) hdd' hTOc (gl.symm.trans ρp) hu hA hB _ (hX1.trans hX2)
