-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.RL.inI_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:01:41.816347+00:00
-- url     : https://prove2.me/submissions/c7c2e351-80d3-4d5a-b4fb-b10379307e66

import Mathlib
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_21.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_CmpOfMemX
import Definitions.hex_3e.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_Pi0PowSmulInjective
import Theorems.hex_60.hex_56.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_RL_map____efa85b04e8e0
import Theorems.hex_c5.hex_9a.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_RL_inPN_map
import Theorems.hex_bf.hex_04.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_RL_dl_map
import Theorems.hex_e6.hex_32.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_RL_polesFin_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.RL
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
variable {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
variable (hc₁ : IsCrys PD T₁.ρ) (hc₂ : IsCrys PD T₂.ρ)
include hc₁ hc₂
namespace Formalism.MainNotions.N.Pv.LocalLengthBound.RL
theorem _root_.solution {i : ZMod n} {x : W.DD T₁} (h : Formalism.MainNotions.CrystallineLiftingInputs.InI W T₁ i x) :
    Formalism.MainNotions.CrystallineLiftingInputs.InI W T₂ i (W.map F x) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨dl_map W F hc₁ hc₂ h1, polesFin_map W F hc₁ hc₂ h2, ?_⟩
  rw [← map_γ', ← map_sub]
  exact inPN_map W F hc₁ hc₂ h3
end Formalism.MainNotions.N.Pv.LocalLengthBound.RL
