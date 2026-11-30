-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveSpd.IntDeriv.continuous_comp_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:17:45.750263+00:00
-- url     : https://prove2.me/submissions/6f871fb5-600b-4245-a8a1-1d84a6054ed2

import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_06.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivIntegralCompactSupport
import Theorems.hex_64.hex_db.Thm_GlobalTheory_CompanionTheory_WaveSpd_IntDeriv_continuous_val_G
import Theorems.hex_3f.hex_56.Thm_GlobalTheory_CompanionTheory_WaveSpd_val_mem_GLs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace Topology
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveSpd GlobalTheory.CompanionTheory.WaveSpd.IntDeriv
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.WaveSpd.IntDeriv
theorem _root_.solution {W : Type} [TopologicalSpace W] {f : ℝ → Mat n → W}
    (h : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ GLs n)) :
    Continuous (fun p : ℝ × G n => f p.1 p.2.val) := by
  have hm : Continuous (fun p : ℝ × G n => ((p.1, p.2.val) : ℝ × Mat n)) :=
    continuous_fst.prodMk (continuous_val_G.comp continuous_snd)
  exact h.comp_continuous hm (fun p => ⟨Set.mem_univ _, val_mem_GLs p.2⟩)
end GlobalTheory.CompanionTheory.WaveSpd.IntDeriv
