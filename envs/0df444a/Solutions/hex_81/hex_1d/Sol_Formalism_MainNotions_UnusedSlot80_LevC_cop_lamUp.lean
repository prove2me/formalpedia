-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LevC.cop_lamUp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:06:52.350075+00:00
-- url     : https://prove2.me/submissions/7bacafdf-6528-4ddb-98b0-e2190c8edf04

import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_62.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoprimeFrobeniusUniformizerPowers
import Theorems.hex_69.hex_5b.Thm_Formalism_MainNotions_UnusedSlot80_LevC_ps_succ
import Theorems.hex_d9.hex_e6.Thm_Formalism_MainNotions_UnusedSlot80_LevC_cop_symm
import Theorems.hex_06.hex_44.Thm_Formalism_MainNotions_UnusedSlot80_LevC_cop_mul
import Theorems.hex_a4.hex_f4.Thm_Formalism_MainNotions_UnusedSlot80_LevC_cop_pow
import Theorems.hex_4f.hex_ee.Thm_Formalism_MainNotions_UnusedSlot80_LevC_cop_prod
import Theorems.hex_24.hex_c7.Thm_Formalism_MainNotions_UnusedSlot80_LevC_coprime_uniformizer_first_factor
import Theorems.hex_d9.hex_7c.Thm_Formalism_MainNotions_UnusedSlot80_LevC_coprime_frobenius_uniformizer_powers
import Theorems.hex_95.hex_8e.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ArcC_lam_mem_A__201674a60459
import Theorems.hex_f6.hex_7d.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers_ps_mem_A__f9d601f1e702
import Theorems.hex_0e.hex_7d.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR___A__460f1b0d830e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
variable [IsDomain O]
namespace Formalism.MainNotions.UnusedSlot80.LevC
theorem _root_.solution (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) (hp0 : ((PD.p : ℕ) : O) ≠ 0)
    (A : Formalism.MainNotions.ArcLiftingSetup.ArcP n) (c' : ZMod n) (e N : ℕ) :
    Cop W (W.π₀ * LamUp W A c' e ^ 2) (Formalism.MainNotions.ArcLiftingSetup.ps W 0 ^ N) := by
  have hp0Δ : Formalism.MainNotions.ArcLiftingSetup.ps W 0 ∈ W.AΔ := Formalism.MainNotions.UnusedSlot80.PhiPowers.ps_mem_AΔ W hR.1 0
  have hps : ∀ s, Formalism.MainNotions.ArcLiftingSetup.ps W s ∈ W.AΔ := Formalism.MainNotions.UnusedSlot80.PhiPowers.ps_mem_AΔ W hR.1
  have hU : Cop W (LamUp W A c' e) (Formalism.MainNotions.ArcLiftingSetup.ps W 0) := by
    unfold LamUp Formalism.MainNotions.ArcLiftingSetup.abelian₂
    rw [map_prod]
    refine cop_prod W _ _ (fun s => ?_) hp0Δ fun s _ => ?_
    · rw [map_pow, ← ps_succ]; exact W.AΔ.pow_mem (hps _) _
    · rw [map_pow, ← ps_succ]
      exact cop_pow W (hps _) hp0Δ (coprime_frobenius_uniformizer_powers W hR hp0 (s + 1) (by omega)) _
  have hUΔ : LamUp W A c' e ∈ W.AΔ :=
    Formalism.MainNotions.UnusedSlot80.ToolsR.φ_AΔ (Formalism.MainNotions.UnusedSlot80.ArcC.lam_mem_AΔ W hR.1 A _ e)
  have h1 : Cop W (W.π₀ * LamUp W A c' e ^ 2) (Formalism.MainNotions.ArcLiftingSetup.ps W 0) :=
    cop_mul W hR.1 hp0Δ (coprime_uniformizer_first_factor W) (cop_pow W hUΔ hp0Δ hU 2)
  have hxΔ : W.π₀ * LamUp W A c' e ^ 2 ∈ W.AΔ := W.AΔ.mul_mem hR.1 (W.AΔ.pow_mem hUΔ 2)
  exact cop_symm W (cop_pow W hp0Δ hxΔ (cop_symm W h1) N)
end Formalism.MainNotions.UnusedSlot80.LevC
