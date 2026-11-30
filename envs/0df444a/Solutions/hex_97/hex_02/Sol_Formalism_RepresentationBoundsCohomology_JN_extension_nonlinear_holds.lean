-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JN.extension_nonlinear_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:50:08.865225+00:00
-- url     : https://prove2.me/submissions/c55e86d7-4cb5-4f32-b7e9-2e73796ddb2e

import Definitions.hex_f5.hex_cc.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_LiftCaseAHerrSources
import Definitions.hex_2f.hex_52.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_InvariantsShortExact
import Definitions.hex_18.hex_35.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_GammaSubOneInvariantsHolds
import Definitions.hex_57.hex_da.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_LiftCaseAHerrSources
import Theorems.hex_e9.hex_02.Thm_P2M_Formalism_RepresentationBoundsCohomology_JN_card_unit__93f8584c3b66
import Theorems.hex_c2.hex_b9.Thm_Formalism_RepresentationBoundsCohomology_JN_delta_basis_holds
import Theorems.hex_9a.hex_87.Thm_Formalism_RepresentationBoundsCohomology_JN_gamma_sub_one_invariants_holds
import Theorems.hex_91.hex_a6.Thm_Formalism_RepresentationBoundsCohomology_JN_invariants_exist_holds
import Theorems.hex_79.hex_70.Thm_Formalism_RepresentationBoundsCohomology_JN_invariants_short_exact
import Theorems.hex_81.hex_20.Thm_Formalism_RepresentationBoundsCohomology_JN_wach_invariants_holds
import Theorems.hex_6b.hex_6f.Thm_Formalism_RepresentationBoundsCohomology_N1_wach_top_statement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JN
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.JN
theorem _root_.solution : StatExtNL := by
  intro ℓ _ A A₀ _ _ _ _ S B Δ _ _ _ IB ι _ pr D _ _ _ _ W ρ M₀ D' _ _ _ _ V J Hh _ _ cl Hf M h H hs hR
    hD hP2 hP5 hL hM hH hcard hΔ hGQ hcap hJ hE κ hκ
  obtain ⟨Dp, Dt, i1, i2, i3, i4, i5, i6, i7, i8, Wp, Wt, E, ρp, ρt, e, p2p, p2t, p5p, p5t, lp, lt, p6,
    dp, dt, hι, hπ, he, hφe, hγe, hρe, hdict⟩ := hE κ hκ
  obtain ⟨np, κp, _, bp, hbp⟩ := delta_basis_holds ℤ_[ℓ] A S Δ ι pr Dp Wp ρp hR (card_unit' ℓ A _ hcard) dp
  obtain ⟨nt, κt, _, bt, hbt⟩ := delta_basis_holds ℤ_[ℓ] A S Δ ι pr Dt Wt ρt hR (card_unit' ℓ A _ hcard) dt
  obtain ⟨sp, fp, gp, -, -⟩ := dp
  obtain ⟨st, ft, gt, -, -⟩ := dt
  obtain ⟨Dp', k1, k2, k3, k4, jp, φp, γp, x1, x2, x3, x4, x5, x6⟩ :=
    invariants_exist_holds ℤ_[ℓ] A A₀ S B Δ IB ι pr Dp Wp ρp sp fp gp
  obtain ⟨Dt', m1, m2, m3, m4, jt, φt, γt, y1, y2, y3, y4, y5, y6⟩ :=
    invariants_exist_holds ℤ_[ℓ] A A₀ S B Δ IB ι pr Dt Wt ρt st ft gt
  have g9p := gamma_sub_one_invariants_holds ℤ_[ℓ] A A₀ S B Δ IB ι pr Dp Wp ρp κp bp hs p2p sp np hbp gp hcap
  have g9t := gamma_sub_one_invariants_holds ℤ_[ℓ] A A₀ S B Δ IB ι pr Dt Wt ρt κt bt hs p2t st nt hbt gt hcap
  obtain ⟨Vp, Jp, ep, epφ, epγ⟩ := wach_invariants_holds ℤ_[ℓ] A A₀ S B Δ IB ι pr Dp Wp ρp M h M₀ Dp' jp φp γp hs
    hΔ hGQ p5p hM x1 x2 x3 x4 x5 x6 g9p
  obtain ⟨Vt, Jt, et, etφ, etγ⟩ := wach_invariants_holds ℤ_[ℓ] A A₀ S B Δ IB ι pr Dt Wt ρt M h M₀ Dt' jt φt γt hs
    hΔ hGQ p5t hM y1 y2 y3 y4 y5 y6 g9t
  obtain ⟨-, -, -, hsat, -⟩ := wach_top_statement ℤ_[ℓ] A S ι pr D Dp Dt W Wp Wt E M h M₀ H H hR hD hP2 p2p p2t hP5
    p5p p5t hL lp lt p6 hM (fun i => by have := hH i; omega) hH
  have cp : Jp.Compat := ⟨by rw [ep, epφ]; exact x4, by rw [ep, epγ]; exact x5⟩
  have ct : Jt.Compat := ⟨by rw [et, etφ]; exact y4, by rw [et, etγ]; exact y5⟩
  obtain ⟨Sq, hSι, hSπ⟩ := invariants_short_exact ℤ_[ℓ] A A₀ S B Δ IB ι pr D Dp Dt W Wp Wt E ρ ρp ρt M₀ D' Dp' Dt'
    V Vp Vt J Jp Jt hJ cp ct hι hπ hsat
  obtain ⟨e', he'⟩ := (Jt.j_range e).1 hρe
  refine ⟨{ Dp := Dp', Dt := Dt', Wp := Vp, Wt := Vt, S := Sq, e := e', e_mem := ?_, φe := ?_,
            γe := ?_ }, Dp, Dt, i1, i2, i3, i4, i5, i6, i7, i8, Wp, Wt, E, ρp, ρt, Jp, Jt, p2p, p2t, p5p,
    p5t, lp, lt, p6, cp, ct, ⟨np, hπ, st⟩, hSπ, ?_⟩
  · exact (Jt.j_N e').2 fun i => by rw [he']; exact he i
  · exact Jt.j_inj (funext fun i => by rw [ct.1, he', hφe])
  · exact Jt.j_inj (funext fun i => by rw [ct.2, he', hγe])
  · intro c x p h1 h2 h3
    refine hdict c (Jp.j x) p ((Jp.j_range _).2 ⟨x, rfl⟩) (fun i => ?_) (fun i => ?_) (fun i => ?_)
    · have h1' : Sq.π.f x = c • e' := h1
      rw [← hSπ, h1', map_smul, he']
      rfl
    · have h2' : Sq.ι.f (p : D' × D').1 = Vp.φ x - x := h2
      rw [← hSι, h2', map_sub, Pi.sub_apply, cp.1]
    · have h3' : Sq.ι.f (p : D' × D').2 = Vp.γ x - x := h3
      rw [← hSι, h3', map_sub, Pi.sub_apply, cp.2]
end Formalism.RepresentationBoundsCohomology.JN
