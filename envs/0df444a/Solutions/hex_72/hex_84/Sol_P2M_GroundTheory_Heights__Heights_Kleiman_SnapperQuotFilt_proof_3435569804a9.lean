-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SnapperQuotFilt_proof_3435569804a9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:42:34.059683+00:00
-- url     : https://prove2.me/submissions/b039ed45-34fc-4f7a-a99e-c909061d02f9

import Mathlib
import Definitions.hex_33.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_HomogeneousComponentMulForm
import Definitions.hex_0e.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepTwoFilt
import Definitions.hex_a5.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationExists
import Definitions.hex_72.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PExtension
import Definitions.hex_94.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepTwoPiece
import Definitions.hex_35.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PIdealTwistFamily
import Definitions.hex_ee.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSnapperQuotFiltX
import Theorems.hex_6b.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Domination_Conductor_proof_360c8994b5ee
import Theorems.hex_75.hex_48.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Domination_Generic_proof_f0afc2d97b29
import Theorems.hex_c9.hex_10.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Domination_Normal_proof_52035cac6f86
import Theorems.hex_50.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Domination_proof_6b64442cb5fb
import Theorems.hex_c6.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Extension_proof_3fa22c8847fa
import Theorems.hex_3b.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_IdealTwistFamily_exists_finset_forms_7e62cb2b7e9a
import Theorems.hex_88.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_IdealTwistFamily_proof_063604fa480a
import Theorems.hex_07.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_Exists_proof_9fa489fa0269
import Theorems.hex_06.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SnapperQuotFilt_fg_of_le_cd87d9f58845
import Theorems.hex_0c.hex_19.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SnapperQuotFilt_le_of_forms_8d90d8ecdbb7
import Theorems.hex_7b.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SnapperQuotFilt_smul_mem_gmul_7802f5c56b4b
import Theorems.hex_99.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SnapperQuotFilt_tilde_gmul_le_fcc9035f3d08
import Theorems.hex_aa.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SnapperQuotFilt_tilde_gsup_9c2d8e0e19eb
import Theorems.hex_0e.hex_37.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SnapperQuotFilt_tilde_mono_f91653fcd91e
import Theorems.hex_ac.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SnapperQuotFilt_twistPows_eq_1c2add2714bc
import Theorems.hex_38.hex_74.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SnapperQuotFilt_twist_twist_a941cbd44f76
import Theorems.hex_32.hex_01.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Filt_proof_9022de73d5f7
import Theorems.hex_a3.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_proof_f61d8bfb0d82
import Theorems.hex_64.hex_af.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_twistSys_sub_mul_ed3d7223ab6a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u v w
open SnapperQuotFilt
namespace GroundTheory.Heights₂.Heights.Kleiman
namespace SnapperQuotFilt
theorem _root_.solution : SnapperQuotFilt.Statement.{u, v, w} := by
  intro k _ Ω _ _ N x E _ _ _ _ F₁ F₂ hfg hle J hJ hxJ hJF
  classical
  have hfg₂ : ∀ I, (F₂.sub I).FG := fg_of_le F₁ F₂ hfg hle
  obtain ⟨M₁, -, hM₁⟩ := Extension.proof k Ω N x E F₁ hfg
  obtain ⟨M₀, -, hM₀⟩ := Extension.proof k Ω N x E F₂ hfg₂
  obtain ⟨H, hHJ, hHspan, hHhom⟩ := IdealTwistFamily.exists_finset_forms J hJ
  set hs : Fin H.card → Poly k N := fun l => (H.equivFin.symm l : Poly k N) with hs_def
  have hrange : Set.range hs = ↑H := by
    ext f
    constructor
    · rintro ⟨l, rfl⟩
      exact (H.equivFin.symm l).2
    · intro hf
      exact ⟨H.equivFin ⟨f, hf⟩, by simp [hs_def]⟩
  have hhom : ∀ l, (hs l).IsHomogeneous (hs l).totalDegree := fun l => hHhom _ (H.equivFin.symm l).2
  have hsJ : ∀ l, hs l ∈ J := fun l => hHJ (H.equivFin.symm l).2
  set A := gsup M₁ M₀ with hA_def
  set B := gsup M₀ (gmul A hs fun l => (hs l).totalDegree) with hB_def
  have hA : ∀ I, A.tilde 0 I = F₁.sub I := fun I => by
    rw [hA_def, tilde_gsup, hM₁, hM₀]
    exact sup_eq_left.mpr (hle I)
  have hB : ∀ I, B.tilde 0 I = F₂.sub I := fun I => by
    rw [hB_def, tilde_gsup, hM₀]
    exact sup_eq_left.mpr ((tilde_gmul_le A hs _ hhom hsJ F₁.toSubSystem (fun I => (hA I).le) I).trans (hJF I))
  have hBA : ∀ c, B.piece c ≤ A.piece c := fun c => by
    refine sup_le le_sup_right (Submodule.span_le.mpr ?_)
    rintro _ ⟨l, b, m, hm, hb, rfl⟩
    have := A.smul_mem _ b (hs l) m (hhom l) hm
    rwa [hb] at this
  have hkill : ∀ (f : Poly k N) (e : ℕ), f ∈ J → f.IsHomogeneous e → ∀ (a : ℤ), ∀ z ∈ A.piece a,
      aeval x f • z ∈ B.piece (a + e) := fun f e hf hfe a z hz =>
    Submodule.mem_sup_right (smul_mem_gmul A hs _ hhom (by rw [hrange, hHspan]) hf hfe hz)
  obtain ⟨n, Nf, g, deg, pr, h0, hlast, hk⟩ :=
    StepTwo.Filt.proof PrimeFiltration.Exists.proof k Ω N x E A B hBA J hkill
  have hstep : ∀ (j : Fin n) (c : ℤ), (Nf j.castSucc).piece c ≤ (Nf j.succ).piece c := fun j c => by
    rw [(hk j).2.2.2.2.2.1 c]
    exact le_sup_left
  have hmono : ∀ (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) (c : ℤ),
      (Nf ⟨i, by omega⟩).piece c ≤ (Nf ⟨j, by omega⟩).piece c := by
    intro i j hij hj c
    induction j with
    | zero =>
      obtain rfl : i = 0 := by omega
      exact le_rfl
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le hij with h | h
      · subst h
        exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hstep ⟨j, by omega⟩ c)
  have hNf : ∀ m (hm : m ≤ n), Nf ⟨min m n, by omega⟩ = Nf ⟨m, by omega⟩ := fun m hm =>
    congrArg Nf (Fin.ext (Nat.min_eq_left hm))
  set G : ℕ → SubFamily k x E := fun m => tildeFam (Nf ⟨min m n, by omega⟩) with hG_def
  have hGle : ∀ m I, (G m).sub I ≤ F₁.sub I := fun m I => by
    rw [← hA, ← hlast]
    exact tilde_mono (hmono _ n (by omega) le_rfl) 0 I
  refine ⟨n, G, pr, fun m => -deg m, fun m I => fg_of_le F₁ (G m) hfg (hGle m) I, ?_, ?_, ?_, ?_, ?_⟩
  · refine SubSystem.ext_sub fun I => ?_
    change (Nf ⟨min 0 n, _⟩).tilde 0 I = F₂.sub I
    rw [hNf 0 (Nat.zero_le n), Fin.mk_zero, h0, hB]
  · refine SubSystem.ext_sub fun I => ?_
    change (Nf ⟨min n n, _⟩).tilde 0 I = F₁.sub I
    rw [hNf n le_rfl]
    change (Nf (Fin.last n)).tilde 0 I = F₁.sub I
    rw [hlast, hA]
  · intro m hm I
    change (Nf ⟨min m n, _⟩).tilde 0 I ≤ (Nf ⟨min (m + 1) n, _⟩).tilde 0 I
    rw [hNf m hm.le, hNf (m + 1) hm]
    exact tilde_mono (hstep ⟨m, hm⟩) 0 I
  · intro m
    obtain ⟨hp, hh, -, hJf, -⟩ := hk m
    exact ⟨hp, hh, le_of_forms hJ hJf⟩
  · intro m t L n' c
    obtain ⟨hp, -, -, -, hg, hN, hiff⟩ := hk m
    dsimp only
    have e1 : (G (m + 1)).toSubSystem = (Nf m.succ).tildeSys 0 := by
      change (Nf ⟨min (m + 1) n, _⟩).tildeSys 0 = _
      rw [hNf _ m.2]
      rfl
    have e2 : (G m).toSubSystem = (Nf m.castSucc).tildeSys 0 := by
      change (Nf ⟨min m n, _⟩).tildeSys 0 = _
      rw [hNf _ m.2.le]
      rfl
    have hs1 : ∀ T : SubSystem k x E, (T.twistPows t (fun j => (L j).toSubSystem) n').twist (twistSys k x c) =
        T.twist ((powsBundle t L n').toSubSystem.twist (twistSys k x c)) := fun T => by
      rw [twistPows_eq, twist_twist]
    have ht1 : ((twistSys k x (-deg m)).twistPows t (fun j => (L j).toSubSystem) n').twist (twistSys k x c) =
        (powsBundle t L n').toSubSystem.twist (twistSys k x (c - deg m)) := by
      rw [twistPows_eq]
      refine SubSystem.ext_sub fun I => ?_
      simp only [SubSystem.twist_sub_eq_mul_of_line]
      rw [sub_eq_add_neg, ← twistSys_sub_mul]
      ring
    have ht2 : (((twistSys k x (-deg m)).twist (idealSys x (pr m))).twistPows t (fun j => (L j).toSubSystem)
        n').twist (twistSys k x c) =
        ((powsBundle t L n').toSubSystem.twist (twistSys k x (c - deg m))).twist (idealSys x (pr m)) := by
      rw [twistPows_eq]
      refine SubSystem.ext_sub fun I => ?_
      simp only [SubSystem.twist_sub_eq_mul_of_line]
      rw [sub_eq_add_neg, ← twistSys_sub_mul]
      ring
    rw [e1, e2, hs1, hs1, ht1, ht2]
    exact ⟨pieceIso (Nf m.castSucc) (Nf m.succ) (powsBundle t L n') c hp hg hN hiff⟩
end SnapperQuotFilt
end GroundTheory.Heights₂.Heights.Kleiman
