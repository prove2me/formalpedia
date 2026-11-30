-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.framepf_hyps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:31:01.859824+00:00
-- url     : https://prove2.me/submissions/52cb470f-2bf5-4e86-9930-cee11f64c17d

import Definitions.hex_4e.hex_f4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfDict
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_6a.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdCondition
import Definitions.hex_e1.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfHyp
import Theorems.hex_7d.hex_a8.Thm_Formalism_MainNotions_N_Ln34_framepf_hyp_bas
import Theorems.hex_73.hex_59.Thm_Formalism_MainNotions_N_Ln34_framepf_hyp_local
import Theorems.hex_d8.hex_1e.Thm_Formalism_MainNotions_N_Ln34_frame_uniformiser_unit_multiple
import Theorems.hex_f3.hex_57.Thm_Formalism_MainNotions_N_Ln34_ramification_quotient_pos
import Theorems.hex_17.hex_0e.Thm_Formalism_MainNotions_N_Ln34_framepf_hyp_arith
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
set_option maxHeartbeats 1000000
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (h1 : adm1 D HW F Cm) (l : ℕ) [hpf : Fact l.Prime] (hl : l ≠ 2)
    (K LL : FinExt l) (hG : Good K 1 LL) (π' : LetA ↥(OL LL) (finrank ℚ_[l] ↥(K0 K)))
    (E : ZMod (finrank ℚ_[l] ↥(K0 K)) → Polynomial ↥(OL LL))
    (hR : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations ((HW l).W K 1 LL hG) (eK K) (sK l K) π' E)
    (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (hT : IsCrys ((D.loc l).PD K) T.ρ)
    (c : ZMod (finrank ℚ_[l] ↥(K0 K))) (h' : ℕ) :
    Nonempty (FramepfBas ((HW l).W K 1 LL hG) T) ∧
    (∀ j, PowerSeries.constantCoeff (π' j) = 0) ∧
    (∀ δ ∈ ((HW l).W K 1 LL hG).DelF, ((HW l).W K 1 LL hG).γA δ π' = π') ∧
    (∀ a ∈ ((HW l).W K 1 LL hG).AΔ, ∃! f : ZMod (finrank ℚ_[l] ↥(K0 K)) → PowerSeries ↥(OL LL),
      ∀ j, a j = PowerSeries.subst (π' j) (f j)) ∧
    (∀ δ ∈ ((HW l).W K 1 LL hG).DelF,
      PowerSeries.constantCoeff (((HW l).W K 1 LL hG).γ₀ δ PowerSeries.X) = 0) ∧
    IsUnit (algebraMap (LetA ↥(OL LL) (finrank ℚ_[l] ↥(K0 K))) ((HW l).W K 1 LL hG).EE π') ∧
    (∀ y ∈ ((HW l).W K 1 LL hG).NΔ T, ∃ d ∈ ((HW l).W K 1 LL hG).N T,
      ((HW l).W K 1 LL hG).γD T ((HW l).W K 1 LL hG).gam y - y = π' • d) ∧
    ((HW l).W K 1 LL hG).gamK = ((HW l).W K 1 LL hG).gam ∧
    ∃ Fs : PowerSeries ↥(OL LL),
      ((HW l).W K 1 LL hG).γ₀ ((HW l).W K 1 LL hG).gam (π' (c - 1)) =
        PowerSeries.subst (π' (c - 1)) (PowerSeries.X * Fs) ∧
      PowerSeries.constantCoeff Fs =
        ((((HW l).W K 1 LL hG).χΓ ((HW l).W K 1 LL hG).gam : (↥(OL LL))ˣ) : ↥(OL LL)) ^ sK l K ∧
      (∀ y : ℕ, 1 ≤ y →
        (((((HW l).W K 1 LL hG).χΓ ((HW l).W K 1 LL hG).gam : (↥(OL LL))ˣ) : ↥(OL LL)) ^ sK l K) ^ y ≠ 1) ∧
      ∃ aσ : ↥(OL LL), (l : ↥(OL LL)) ^ sigA l (sK l K) h' =
        aσ * ∏ y ∈ Finset.Ico 1 (MK l K h'),
          ((((((HW l).W K 1 LL hG).χΓ ((HW l).W K 1 LL hG).gam : (↥(OL LL))ˣ) : ↥(OL LL)) ^ sK l K) ^ y - 1) := by
  obtain ⟨π'₀, w₀, hw₀, hm₀⟩ := frame_uniformiser_unit_multiple D HW F Cm h1 l hl K LL hG T hT
  have hs := ramification_quotient_pos l hl K LL hG
  obtain ⟨hπ0, hπΔ, hsub, hX0, hEE, hγN, Fs, hγc, hcc⟩ :=
    framepf_hyp_local _ T (eK K) (sK l K) hs π' E hR π'₀ w₀ hw₀ hm₀ c
  obtain ⟨hne, hpr⟩ := framepf_hyp_arith D HW l hl K LL hG h' hs
  exact ⟨framepf_hyp_bas _ T π'₀ hm₀, hπ0, hπΔ, hsub, hX0, hEE, hγN,
    ((HW l).W K 1 LL hG).gamK_eq_one ((HW l).W_s K 1 LL hG) (by rw [(D.loc l).PD_p K]; exact hl),
    Fs, hγc, hcc, hne, hpr⟩
end Formalism.MainNotions.N.Ln34
