-- Prove2me | solution 1 for Formalism.MainNotions.G.ChartsLv.levelsG_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:30:57.094927+00:00
-- url     : https://prove2.me/submissions/0fbc3260-8db3-4755-ad8f-ef011f0a5ac8

import Definitions.hex_c4.hex_b7.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_LevelsOfChChartsCover
import Definitions.hex_c8.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_BaseLevels_LevelsGEmpty
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChartsLv
open Formalism.L2.G
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
  {L : ColLevel R F E sp gp C A clsLat} {p : ℕ} {G : GAtP p}
variable (X : Formalism.L2.Herm.GLevTie L G) (Fl : Fills G) (M : ℕ) (Nj : ℕ → ℕ)
    (hN : ∀ i, i < M → G.P.m + (i + 1) * (Fl.t + 1) + 1 = Nj i) (Ch : ∀ i, i < M → Type) [∀ i h, Finite (Ch i h)]
    (St : ∀ i (h : i < M), Ch i h → ChartG X (Nj i))
namespace Formalism.MainNotions.G.ChartsLv
theorem _root_.solution (j : ℕ) (hj : M < j) : IsEmpty ((levelsG X Fl M Nj hN Ch St).comp j) := by
  cases j with
  | zero => omega
  | succ j => exact ⟨fun c => absurd c.1 (by omega)⟩
end Formalism.MainNotions.G.ChartsLv
