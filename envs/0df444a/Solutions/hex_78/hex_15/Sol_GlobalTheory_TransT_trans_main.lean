-- Prove2me | solution 1 for GlobalTheory.TransT.trans_main
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:11:07.476624+00:00
-- url     : https://prove2.me/submissions/0337e81e-7d23-4aac-83e6-05089744952f

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_fe.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralRowFrameMapIsometry
import Definitions.hex_a4.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameAdmissibleOfCongrUnitriangularStatement
import Definitions.hex_ee.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagCoefIntegralOfLocalIntegralStatement
import Definitions.hex_4d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvUnitriangularMoveFrameMemFlagSubspaceStatement
import Definitions.hex_3f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTermTranslateByAdaptedLatticeAutomorphisms
import Theorems.hex_3e.hex_96.Thm_Formalism_L2_SG_Pf_IsLift_mapL
import Theorems.hex_e8.hex_f8.Thm_Formalism_L2_SG_Pf_ratPt_holds
import Theorems.hex_f1.hex_98.Thm_Formalism_L2_SG_Saturated_mapL_mul
import Theorems.hex_da.hex_8e.Thm_GlobalTheory_FrameIsom_frameOK_mapLF
import Theorems.hex_5b.hex_4f.Thm_GlobalTheory_TransT_frame_locP
import Theorems.hex_b4.hex_27.Thm_GlobalTheory_TransT_isAdmissible_flagPair_of_unitriangular_left_automorphism
import Theorems.hex_cb.hex_f3.Thm_GlobalTheory_TransT_isAdmissible_flagPair_of_unitriangular_right_automorphism
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
namespace Formalism.L2.SG.Pf
section NLamGrp
open Formalism.MainNotions.S.Lat NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} (Λ : Submodule (𝓞 E) S.V)
  {r : ℕ} {T : E} (F : LFlag S r T)
end NLamGrp
end Formalism.L2.SG.Pf
end
end
section
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
namespace Formalism.L2.SG.Pf
section NLamGrp
open Formalism.MainNotions.S.Lat NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} (Λ : Submodule (𝓞 E) S.V)
  {r : ℕ} {T : E} (F : LFlag S r T)
end NLamGrp
end Formalism.L2.SG.Pf
end
end
section
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
namespace Formalism.L2.SG.Pf
section NLamGrp
open Formalism.MainNotions.S.Lat NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} (Λ : Submodule (𝓞 E) S.V)
  {r : ℕ} {T : E} (F : LFlag S r T)
end NLamGrp
end Formalism.L2.SG.Pf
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
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TransT
open IsDedekindDomain
theorem solution : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), ∀ (t : TauC Y u u'), ∀ a ∈ Aut0 (lf D (X.Fu u)) t.lam, ∀ a' ∈ Aut0 (lf D (X.Fu u')) t.lam', ∃ s : TauC Y u u', s.lam = t.lam ∧ s.lam' = t.lam' ∧ ∃ n ∈ NLam t.lam (lf D (X.Fu u)), ∃ n' ∈ NLam t.lam' (lf D (X.Fu u')), s.lin = n * (a * t.lin * a'⁻¹) * n' := by
  intro D X Y u u' t a ha a' ha'
  have hγ : t.lin ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := t.rep.2.2.1
  have hγΛ : Formalism.HermitianLatticesTheory.gmap t.lin t.lam' = t.lam := t.rep.2.2.2.1
  have hPD := t.rep.2.2.2.2
  have haI : a ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := ha.1.1
  have ha'I : a' ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := ha'.1.1
  have hβ : a * t.lin * a'⁻¹ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ haI hγ) (Subgroup.inv_mem _ ha'I)
  have hβΛ : Formalism.HermitianLatticesTheory.gmap (a * t.lin * a'⁻¹) t.lam' = t.lam := by
    rw [Formalism.L2.SG.Pf.gmap_mul, Formalism.L2.SG.Pf.gmap_inv ha'.2, Formalism.L2.SG.Pf.gmap_mul, hγΛ, ha.2]
  obtain ⟨x, hx⟩ := Formalism.L2.SG.Pf.ratPt_holds D X _ hβ
  have hPDβ : Formalism.L2.SG.TermDef.PD D t.lam (lf D (X.Fu u)) u' (mapLF (a * t.lin * a'⁻¹) (lf D (X.Fu u'))) := by
    have hRow := (Y.rowsOK u).1 _ t.mem
    have hRow' := (Y.rowsOK u').1 _ t.mem'
    have hFO' : FrameOK D t.lam' (lf D (X.Fu u')) := ⟨hRow'.2.1.2.2.2, hRow'.2.2⟩
    have hg : Formalism.MainNotions.S.Lat.gS D ≠ 0 := by
      unfold Formalism.MainNotions.S.Lat.gS; exact Nat.mul_ne_zero (D.host.g_prime 0).ne_zero (D.host.g_prime 1).ne_zero
    have emap : ∀ (β : (VS D).V ≃ₗ[D.host.E] (VS D).V) (hβ : β ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) {T : D.host.E}
        (F : LFlag (VS D) D.R.rS T), mapLF β F = Formalism.L2.SG.Saturated.mapL β hβ F := by
      intro β hβ T F; unfold mapLF; rw [dif_pos hβ]; rfl
    refine ⟨?_, ?_, GlobalTheory.FrameIsom.frameOK_mapLF D _ hβ t.lam' t.lam hβΛ _ _ hFO'⟩
    · rw [emap _ hβ, ← hβΛ]; exact (Formalism.L2.SG.Pf.IsLift_mapL _ hβ _ _).2 hRow'.2.1.2.2.1
    · have hA : IsAdmissible t.lam (Formalism.MainNotions.S.Lat.gS D) (lf D (X.Fu u)) (Formalism.L2.SG.Saturated.mapL t.lin hγ (lf D (X.Fu u'))) := by
        rw [← emap]; exact hPD.2.1
      have hβ2 : t.lin * a'⁻¹ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := Subgroup.mul_mem _ hγ (Subgroup.inv_mem _ ha'I)
      have e : Formalism.L2.SG.Saturated.mapL (a * t.lin * a'⁻¹) hβ (lf D (X.Fu u')) =
          Formalism.L2.SG.Saturated.mapL a haI (Formalism.L2.SG.Saturated.mapL (t.lin * a'⁻¹) hβ2 (lf D (X.Fu u'))) := by
        rw [← Formalism.L2.SG.Saturated.mapL_mul]
        congr 1
      rw [emap _ hβ]
      refine (congrArg (fun G => IsAdmissible t.lam (Formalism.MainNotions.S.Lat.gS D) (lf D (X.Fu u)) G) e).mpr ?_
      exact isAdmissible_flagPair_of_unitriangular_left_automorphism t.lam (Formalism.MainNotions.S.Lat.gS D) hg (lf D (X.Fu u))
        (Formalism.L2.SG.Saturated.mapL (t.lin * a'⁻¹) hβ2 (lf D (X.Fu u'))) a haI ha.2 ha.1.2 hRow.2.1.2.2.2 hRow.2.1.2.2.1
        (isAdmissible_flagPair_of_unitriangular_right_automorphism t.lam t.lam' (Formalism.MainNotions.S.Lat.gS D) hg (lf D (X.Fu u)) (lf D (X.Fu u')) t.lin a' hγ ha'I ha'.2 ha'.1.2
          hRow'.2.1.2.2.2 hRow'.2.1.2.2.1 (frame_locP t.lam (Formalism.MainNotions.S.Lat.gS D) _ hRow.2.1.2.2.2 hRow.2.1.2.2.1) hA)
  let p : GCar X u u' (X.Fu u) (X.Fu u') t.lam t.lam' := ⟨(x, a * t.lin * a'⁻¹), hx, hβ, hβΛ, hPDβ⟩
  let s : TauC Y u u' := ⟨t.lam, t.mem, t.lam', t.mem', Quot.mk _ p⟩
  refine ⟨s, rfl, rfl, ?_⟩
  have heq : Equivalence (GRel X u u' (X.Fu u) (X.Fu u') t.lam t.lam') := by
    refine ⟨fun p => ⟨1, (Formalism.L2.SG.Pf.NLamSub _ _).one_mem, 1, (Formalism.L2.SG.Pf.NLamSub _ _).one_mem, by simp⟩, ?_, ?_⟩
    · rintro p q ⟨n, hn, n', hn', e⟩
      refine ⟨n⁻¹, (Formalism.L2.SG.Pf.NLamSub t.lam _).inv_mem hn, n'⁻¹, (Formalism.L2.SG.Pf.NLamSub t.lam' _).inv_mem hn', ?_⟩
      rw [e]; group
    · rintro p q w ⟨n, hn, n', hn', e⟩ ⟨m, hm, m', hm', e'⟩
      refine ⟨m * n, (Formalism.L2.SG.Pf.NLamSub t.lam _).mul_mem hm hn, n' * m', (Formalism.L2.SG.Pf.NLamSub t.lam' _).mul_mem hn' hm', ?_⟩
      rw [e', e]; group
  have hq : GRel X u u' (X.Fu u) (X.Fu u') t.lam t.lam' p s.rep := by
    have h1 : Quot.mk (GRel X u u' (X.Fu u) (X.Fu u') t.lam t.lam') s.rep = Quot.mk _ p := Quot.out_eq _
    exact heq.symm ((heq.eqvGen_iff).1 (Quot.eqvGen_exact h1))
  obtain ⟨n, hn, n', hn', e⟩ := hq
  exact ⟨n, hn, n', hn', e⟩
