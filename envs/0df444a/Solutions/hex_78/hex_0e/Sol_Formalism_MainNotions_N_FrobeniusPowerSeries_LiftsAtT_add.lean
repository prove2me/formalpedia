-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.LiftsAtT.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:24:05.454121+00:00
-- url     : https://prove2.me/submissions/b77a46c7-d527-4bf7-9d5d-57d58cb97413

import Definitions.hex_bf.hex_0f.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcGamLiftCoreT
import Definitions.hex_80.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Pi0MemADelta
import Theorems.hex_89.hex_2b.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_InFNc_add
import Theorems.hex_96.hex_b5.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_InFNc_smul
import Theorems.hex_c8.hex_3c.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_inMultiple_add
import Theorems.hex_a3.hex_b6.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_InI_add
import Theorems.hex_20.hex_b0.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_Ps_mem
import Theorems.hex_d2.hex_e8.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_RepVV_congr
import Theorems.hex_89.hex_56.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_RepVV_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n) (A : ArcP n) {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    (c : ZMod n) {d : ℕ} (b : Fin d → W.DD T₂) (sol : Fin d → ℕ → Fin d → LL) (k₀ : Fin d)
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace LiftsAtT
theorem _root_.solution {f f' : W.EE} {e : ℕ} (h : LiftsAtT W A F c b sol k₀ f e)
    (h' : LiftsAtT W A F c b sol k₀ f' e) : LiftsAtT W A F c b sol k₀ (f + f') e := by
  unfold LiftsAtT at h h' ⊢
  obtain ⟨w₁, z, hw, ⟨Λ₁, hΛ₁, hΛw₁⟩, hP, hz, hR⟩ := h
  obtain ⟨w₁', z', hw', ⟨Λ₂, hΛ₂, hΛw₂⟩, hP', hz', hR'⟩ := h'
  refine ⟨w₁ + w₁', z + z', TypesA.InI_add W hw hw', ⟨Λ₁ * Λ₂, mul_mem hΛ₁ hΛ₂, ?_⟩, ?_,
    TypesA.InFNc_add W hz hz', ?_⟩
  · have hsplit : (Λ₁ * Λ₂) • (w₁ + w₁') = Λ₂ • (Λ₁ • w₁) + Λ₁ • (Λ₂ • w₁') := by
      rw [smul_add, mul_smul, mul_smul, smul_comm Λ₁ Λ₂ w₁]
    rw [hsplit]
    exact TypesA.InFNc_add W (TypesA.InFNc_smul W (TypesA.Ps_mem W hΛ₂) hΛw₁)
      (TypesA.InFNc_smul W (TypesA.Ps_mem W hΛ₁) hΛw₂)
  · rw [map_add, smul_add]
    exact TypesA.inMultiple_add W hP hP'
  · refine TypesA.RepVV_congr W (TypesA.RepVV_add W hR hR') (by rw [map_add]; abel) fun k => ?_
    rcases eq_or_ne k k₀ with rfl | hk
    · rw [if_pos rfl, if_pos rfl, if_pos rfl, mul_add]
    · rw [if_neg hk, if_neg hk, if_neg hk, add_zero]
end LiftsAtT
end Formalism.MainNotions.N.FrobeniusPowerSeries
