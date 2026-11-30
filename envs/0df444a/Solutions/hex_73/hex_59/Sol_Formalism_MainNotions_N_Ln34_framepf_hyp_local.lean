-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.framepf_hyp_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:21:26.502158+00:00
-- url     : https://prove2.me/submissions/88a7f7ef-9f5a-42ba-b7c2-b821fb58e305

import Definitions.hex_4e.hex_f4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfDict
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_6a.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdCondition
import Definitions.hex_e1.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfHyp
import Theorems.hex_97.hex_3a.Thm_Formalism_MainNotions_N_Ln34_framepf_hyp_cc_subst
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_45.hex_21.Thm_Formalism_MainNotions_N_Ln34_exists_gam_pi_factor
import Theorems.hex_e6.hex_61.Thm_Formalism_MainNotions_N_Ln34_gradNPf_cc_f
import Theorems.hex_bc.hex_4f.Thm_P2M_Formalism_MainNotions_N_Ln34_gradNPf_f__c0fbb1a9ec3e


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
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (e s' : ℕ) (hs : 1 ≤ s') (π' : LetA O n) (E : ZMod n → Polynomial O)
    (hR : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W e s' π' E) (π'₀ : LetA O n) (w₀ : (LetA O n)ˣ)
    (hw₀ : π'₀ = (w₀ : LetA O n) * letπ ^ s') (hm : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T π'₀) (c : ZMod n) :
    (∀ j, PowerSeries.constantCoeff (π' j) = 0) ∧ (∀ δ ∈ W.DelF, W.γA δ π' = π') ∧
    (∀ a ∈ W.AΔ, ∃! f : ZMod n → PowerSeries O, ∀ j, a j = PowerSeries.subst (π' j) (f j)) ∧
    (∀ δ ∈ W.DelF, PowerSeries.constantCoeff (W.γ₀ δ PowerSeries.X) = 0) ∧
    IsUnit (algebraMap (LetA O n) W.EE π') ∧
    (∀ y ∈ W.NΔ T, ∃ d ∈ W.N T, W.γD T W.gam y - y = π' • d) ∧
    ∃ Fs : PowerSeries O, W.γ₀ W.gam (π' (c - 1)) = PowerSeries.subst (π' (c - 1)) (PowerSeries.X * Fs) ∧
      PowerSeries.constantCoeff Fs = ((W.χΓ W.gam : Oˣ) : O) ^ s' := by
  obtain ⟨f, t, hf, -, hEE, hπΔ, hγN⟩ := exists_gam_pi_factor W T e s' hs π' E hR π'₀ w₀ hw₀ hm.2
  obtain ⟨w, hw⟩ := hR.2.2.1
  have hfΔ := gradNPf_fΔ W s' w π' f hw hπΔ hf
  obtain ⟨Fs, hFs, -⟩ := hR.2.1 f hfΔ
  have hπ0 : ∀ j, PowerSeries.constantCoeff (π' j) = 0 := by
    intro j
    have : π' j = (w : LetA O n) j * PowerSeries.X ^ s' := by rw [hw]; rfl
    rw [this, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), mul_zero]
  have hS := PowerSeries.HasSubst.of_constantCoeff_zero' (hπ0 (c - 1))
  have hγc : W.γ₀ W.gam (π' (c - 1)) = PowerSeries.subst (π' (c - 1)) (PowerSeries.X * Fs (c - 1)) := by
    have h : (W.γA W.gam π') (c - 1) = (π' * f) (c - 1) := congrFun hf (c - 1)
    rw [PowerSeries.subst_mul hS, PowerSeries.subst_X hS, ← hFs (c - 1)]
    exact h
  have hcc : PowerSeries.constantCoeff (Fs (c - 1)) = ((W.χΓ W.gam : Oˣ) : O) ^ s' := by
    rw [← framepf_hyp_cc_subst (π' (c - 1)) (Fs (c - 1)) (hπ0 (c - 1)), ← hFs (c - 1)]
    exact gradNPf_cc_f W s' w π' f hw hf (c - 1)
  exact ⟨hπ0, hπΔ, fun a ha => hR.2.1 a ha, fun δ _ => (W.γ₀_X δ).1, hEE, hγN, Fs (c - 1), hγc, hcc⟩
end Formalism.MainNotions.N.Ln34
