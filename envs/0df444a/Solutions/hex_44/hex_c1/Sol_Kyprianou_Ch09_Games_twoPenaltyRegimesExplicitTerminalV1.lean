-- Prove2me | solution 1 for Kyprianou.Ch09.Games.twoPenaltyRegimesExplicitTerminalV1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T21:24:57.717902+00:00
-- url     : https://prove2.me/submissions/5fcde62d-a443-40c6-b334-e8f9b2a20c89
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_1f.hex_bf.Def_Kyprianou_Ch09_GameRegimesExplicitTerminal
import Theorems.hex_44.hex_34.Thm_Kyprianou_Ch09_Games_sourceHighPutGameV1
import Theorems.hex_04.hex_b9.Thm_Kyprianou_Ch09_Games_sourceLowPutThresholdV1
import Theorems.hex_dc.hex_df.Thm_Kyprianou_Ch09_Games_sourceLowPutGameWithExplicitTerminalV1

open MeasureTheory Kyprianou.Ch09 Kyprianou.Ch09.B1 Kyprianou.Ch09.Games
open scoped NNReal
set_option autoImplicit false

/-- The two distinct payoff conventions give their own verified saddles. -/
theorem solution : gameTwoPenaltyRegimesWithExplicitConventions := by
  intro Ω mΩ P iP F X ψ d S Jm K δ W hX hBV hJump hMean hDrift hψ hK hδ hW
  dsimp only
  obtain ⟨hCrit,hHigh⟩ := sourceHighPutGameV1 P F X S ψ W d Jm K δ
    hX hBV hMean hDrift hψ hK hδ hW
  refine ⟨hCrit,hHigh,?_⟩
  intro hSmall
  obtain ⟨z,hz,hUnique⟩ := sourceLowPutThresholdV1 P F X S ψ W d Jm K δ
    hX hBV hMean hDrift hψ hK hδ hW hSmall.2
  refine ⟨z,⟨hz.1,hz.2.1,hz.2.2,?_⟩,?_⟩
  · exact sourceLowPutGameWithExplicitTerminalV1 P F X S ψ W d Jm K δ z
      hX hBV hMean hDrift.2 hψ hK hδ.le hW hz.1 hz.2.1 hz.2.2
  · intro y hy
    exact hUnique y ⟨hy.1,hy.2.1,hy.2.2.1⟩
