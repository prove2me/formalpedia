-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_NTB__pow____dvd_bf188308351f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:32:45.59968+00:00
-- url     : https://prove2.me/submissions/94c3c7d8-433b-492f-8005-4224708e5b95

import Definitions.hex_bf.hex_0f.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcGamLiftCoreT
import Definitions.hex_f8.hex_c0.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SaturationFractionModule
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Definitions.hex_ad.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CmpDSmulLetter
import Definitions.hex_43.hex_5a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_RingDataOfCrystalline
import Theorems.hex_f9.hex_f3.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_NTB_w_mem
import Theorems.hex_49.hex_be.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_ps_mem
import Theorems.hex_ea.hex_8a.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_ps_mem__ea8afa
import Theorems.hex_bf.hex_b7.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__pow_mem_5da806aa3c9a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.NTB
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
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
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.NTB
theorem _root_.solution (hR : GS.RD W) : ∀ s : ℕ, ∀ k < s, ∃ h ∈ W.AΔ, (W.φA ^ s) W.π₀ = ps W k * h := by
  obtain ⟨w, hw, hφ⟩ := w_mem hR
  intro s
  induction s with
  | zero => intro k hk; omega
  | succ s ih =>
    intro k hk
    have e : (W.φA ^ (s + 1)) W.π₀ = (W.φA ^ s) w * (W.φA ^ s) W.π₀ * ps W s ^ (PD.p - 1) := by
      rw [pow_succ, AlgHom.mul_apply, hφ, map_mul, map_mul, map_pow]
      rfl
    have hwm : (W.φA ^ s) w ∈ W.AΔ := GS.φpow_mem W s hw
    have hπm : (W.φA ^ s) W.π₀ ∈ W.AΔ := GS.φpow_mem W s (GS.π₀_mem W)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · obtain ⟨h, hh, he⟩ := ih k hk
      exact ⟨(W.φA ^ s) w * h * ps W s ^ (PD.p - 1),
        W.AΔ.mul_mem (W.AΔ.mul_mem hwm hh) (W.AΔ.pow_mem (GS.ps_mem W s) _), by rw [e, he]; ring⟩
    · have hp2 : PD.p - 1 = (PD.p - 2) + 1 := by have := PD.hp.two_le; omega
      exact ⟨(W.φA ^ k) w * (W.φA ^ k) W.π₀ * ps W k ^ (PD.p - 2),
        W.AΔ.mul_mem (W.AΔ.mul_mem hwm hπm) (W.AΔ.pow_mem (GS.ps_mem W k) _),
        by rw [e, hp2, pow_succ]; ring⟩
end Formalism.MainNotions.N.FrobeniusPowerSeries.NTB
