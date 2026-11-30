-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.gampi_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:21:21.266869+00:00
-- url     : https://prove2.me/submissions/52a2eebc-4c0b-47c9-bc4e-8797c29e1ad0

import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_4e.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GamPiPf
import Theorems.hex_55.hex_6d.Thm_Formalism_MainNotions_N_Ln34_gampi_delta
import Theorems.hex_e0.hex_2b.Thm_Formalism_MainNotions_N_Ln34_gampi_letter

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
theorem _root_.solution (π' π'₀ u : LetA O n) (hu : π'₀ = u * π')
    (hm : ∀ x ∈ W.NΔ T, ∃ x' ∈ W.NΔ T, W.γD T W.gamK x - x = π'₀ • x') :
    GamPi W T π' := by
  intro c x hx
  unfold NcS at hx
  rw [Submodule.mem_inf, Submodule.mem_inf] at hx
  obtain ⟨⟨hxN, hxD⟩, hxL⟩ := hx
  rw [Submodule.restrictScalars_mem] at hxN
  have hxfix : ∀ δ ∈ W.DelF, W.γD T δ x = x := by
    intro δ hδ
    unfold DelS at hxD
    have h1 := (Submodule.mem_iInf _).1 hxD δ
    have h2 := (Submodule.mem_iInf _).1 h1 hδ
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h2
    exact h2
  have hxΔ : x ∈ W.NΔ T := show x ∈ W.N T ∧ ∀ δ ∈ W.DelF, W.γD T δ x = x from ⟨hxN, hxfix⟩
  obtain ⟨x', hx'mem, hx'⟩ := hm x hxΔ
  have hx'N : x' ∈ W.N T := (show x' ∈ W.N T ∧ ∀ δ ∈ W.DelF, W.γD T δ x' = x' from hx'mem).1
  rw [Submodule.mem_inf]
  refine ⟨?_, gampi_letter W T c hxL⟩
  unfold PiNS
  rw [Submodule.mem_inf]
  refine ⟨?_, ?_⟩
  · rw [Submodule.restrictScalars_mem]
    unfold Formalism.MainNotions.DeltaInvariantLattices.aN
    refine Submodule.mem_map.2 ⟨u • x', (W.N T).smul_mem u hx'N, ?_⟩
    unfold Formalism.MainNotions.DeltaInvariantLattices.smulA
    rw [LinearMap.smul_apply, LinearMap.id_apply, hx', hu, pow_one, smul_smul, mul_comm]
  · unfold DelS
    rw [Submodule.mem_iInf]
    intro δ
    rw [Submodule.mem_iInf]
    intro hδ
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    exact gampi_delta W T hxfix δ hδ
end Formalism.MainNotions.N.Ln34
