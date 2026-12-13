-- Prove2me | solution 1 for ElliottHalberstam.bombieriVinogradovPsi
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:39:26.163841+00:00
-- url     : https://prove2.me/submissions/6f54b8aa-c9b6-4a2c-889b-fe745b21b9e1

import Mathlib
import Definitions.hex_7d.hex_d5.Def_EH_SiegelTheorem
import Theorems.hex_fe.hex_8b.Thm_ElliottHalberstam_bombieriVinogradov_of_siegelWalfisz
import Theorems.hex_b6.hex_74.Thm_ElliottHalberstam_siegelWalfisz_of_char
import Theorems.hex_76.hex_20.Thm_ElliottHalberstam_siegelWalfiszChar_of_siegel
import Theorems.hex_eb.hex_fa.Thm_ElliottHalberstam_siegel

section
open Finset ArithmeticFunction

namespace ElliottHalberstam

/-- Bombieri–Vinogradov (ψ form) from the Siegel–Walfisz bound for character sums. -/
theorem bombieriVinogradov_of_char (h : SiegelWalfiszCharStatement) :
    BombieriVinogradovStatementPsi :=
  bombieriVinogradov_of_siegelWalfisz (siegelWalfisz_of_char h)

end ElliottHalberstam
end

section
open Finset

open scoped ArithmeticFunction.vonMangoldt

namespace ElliottHalberstam

/-- **Siegel's theorem implies the Bombieri–Vinogradov theorem** (ψ form). -/
theorem bombieriVinogradov_of_siegel (hS : SiegelStatement) : BombieriVinogradovStatementPsi :=
  bombieriVinogradov_of_char (siegelWalfiszChar_of_siegel hS)

end ElliottHalberstam
end

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam
theorem solution : BombieriVinogradovStatementPsi :=
  bombieriVinogradov_of_siegel siegel
