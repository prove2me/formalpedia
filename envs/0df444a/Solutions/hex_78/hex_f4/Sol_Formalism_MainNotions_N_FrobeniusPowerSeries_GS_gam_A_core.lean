-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.GS.gam_A_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:49:33.540438+00:00
-- url     : https://prove2.me/submissions/c5ba89ea-0d97-470e-b55a-1b18eee1a657

import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_70.hex_c3.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConstantCoeffAlgHom
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Theorems.hex_cb.hex_63.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__A_mem_36180636ef9b
import Theorems.hex_5a.hex_18.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_quot_mem
import Theorems.hex_33.hex_97.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_____cc_7c062fb0dc6c
import Theorems.hex_24.hex_da.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_isUnit___qA_3176873f1f0d
import Theorems.hex_58.hex_1b.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS___qA_mem_6e408e7290b1
import Theorems.hex_65.hex_b2.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_______cc_98fda44dbcc3
import Theorems.hex_ed.hex_97.Thm_Formalism_MainNotions_N_WachTwistedLattices_PowerSeriesTruncation_algHom_eq_subst
import Theorems.hex_83.hex_ac.Thm_Formalism_MainNotions_N_WachTwistedLattices_PowerSeriesTruncation_subst_sub_subst_dvd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.GS
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
variable {W}
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.GS
theorem _root_.solution (hR : RD W) {f : LetA O n} (hf : f ∈ W.AΔ) :
    ∃ g ∈ W.AΔ, W.γA W.gam f - f = W.π₀ * qA W * g := by
  have hR' := id hR
  obtain ⟨-, -, ⟨w, hw⟩, hsub⟩ := hR'
  obtain ⟨F, hF⟩ := hsub f hf
  have hcc := π₀₁_cc hR
  have hγcc := γ₀π₀₁_cc hR
  have hs : HasSubst W.π₀₁ := HasSubst.of_constantCoeff_zero' hcc
  have hdiv : ∀ i, ∃ c : PowerSeries O,
      (W.γA W.gam f - f) i = (W.γA W.gam W.π₀ - W.π₀) i * c := by
    intro i
    let ψ : PowerSeries O →ₐ[O] PowerSeries O := (W.γ₀ W.gam).comp (substAlgHom hs)
    have hψX : ψ X = W.γ₀ W.gam W.π₀₁ := by
      show W.γ₀ W.gam (substAlgHom hs X) = _
      rw [coe_substAlgHom, subst_X hs]
    have hψ : ψ (F i) = (F i).subst (W.γ₀ W.gam W.π₀₁) := by
      rw [Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation.algHom_eq_subst ψ (by rw [hψX]; exact hγcc), hψX]
    have e1 : (W.γA W.gam f - f) i = (F i).subst (W.γ₀ W.gam W.π₀₁) - (F i).subst W.π₀₁ := by
      rw [Pi.sub_apply, γA_apply, hF i, ← hψ]
      show _ = (W.γ₀ W.gam) (substAlgHom hs (F i)) - _
      rw [coe_substAlgHom]
      rfl
    obtain ⟨c, hc⟩ := Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation.subst_sub_subst_dvd hγcc hcc (F i)
    exact ⟨c, by rw [e1, hc]; rfl⟩
  choose c hc using hdiv
  have hfc : W.γA W.gam f - f = (W.γA W.gam W.π₀ - W.π₀) * c := funext hc
  refine ⟨(w : LetA O n) * c, quot_mem W π₀qA_mem (isUnit_π₀qA hR) ?_, ?_⟩
  · have : W.π₀ * qA W * ((w : LetA O n) * c) = W.γA W.gam f - f := by rw [hfc, hw]; ring
    rw [this]
    exact W.AΔ.sub_mem (γA_mem W _ hf) hf
  · rw [hfc, hw]; ring
end Formalism.MainNotions.N.FrobeniusPowerSeries.GS
