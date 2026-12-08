-- Prove2me | solution 2 for Formalism.L2.Col.MramH_mu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T01:48:08.392964+00:00
-- url     : https://prove2.me/submissions/aeb48b89-4fa2-4f2e-959e-8b0c361e1747

import Mathlib
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Theorems.hex_2f.hex_84.Thm_Formalism_L2_Col_T2_log_det_szGram_div
import Theorems.hex_e1.hex_ae.Thm_Formalism_L2_Col_GSD_Slice_mu_ram
import Theorems.hex_1c.hex_7a.Thm_Formalism_L2_Col_map_split_ColRamV
import Theorems.hex_20.hex_80.Thm_Formalism_L2_Col_integral_delta_ne_bot
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_d1.hex_20.Thm_Formalism_L2_Col_GSD_exists_slice
import Theorems.hex_e9.hex_37.Thm_Formalism_L2_Col_MramH_numbers
import Theorems.hex_0a.hex_c6.Thm_Formalism_L2_Col_card_resU
import Theorems.hex_18.hex_da.Thm_Formalism_L2_Col_colDel_dia
import Theorems.hex_e2.hex_17.Thm_Formalism_L2_Col_colDiaFree
import Theorems.hex_4c.hex_36.Thm_Formalism_L2_Col_colRat
import Theorems.hex_c2.hex_01.Thm_Formalism_L2_Col_thl_colDel_isLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField ComplexOrder IsDedekindDomain
open scoped Matrix Kronecker
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.DIV Formalism.LFunctionChainParameters.LLcv
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m) (hX : X.Ok)
open Classical
namespace Formalism.L2.Col
theorem _root_.solution (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) (u : Pr.Word) (hT : 2 < Pr.T u) :
    (MramH W Ch hX u).mu =
      (Mu0H W Ch hX u).mu - (X.f : ℝ) * Real.log ((Pr.T u : ℝ) - 1) / ((Pr.T u : ℝ) - 2) := by
  have := hX.cplxK
  let _ : ∀ P : {P // P ∈ Pr.vT u}, Fintype (𝓞 X.E ⧸ P.1.asIdeal)ˣ := fun P => fintypeResU P.1
  obtain ⟨σ⟩ := (colGSD W Ch u 0).exists_slice (DiaG X.E (Pr.vT u)) (colDiaFree W Ch hX hPr hbig u)
  have hcard : ∀ P : {P // P ∈ Pr.vT u}, Fintype.card (𝓞 X.E ⧸ P.1.asIdeal)ˣ = Pr.T u - 1 := fun P => by
    rw [← Nat.card_eq_fintype_card, card_resU hPr u P]
  have hS0 := integral_delta_ne_bot W Ch hX hPr hbig u
  have key := σ.mu_ram (colRat W Ch hX u 0) (colOk W Ch hX u 0) (thl_colDel_isLattice W Ch u 0)
    (colDel_dia W Ch u 0) hS0 (fun P => by rw [hcard P]; omega) (MramV W Ch u) (map_split_ColRamV W Ch u 0 σ)
  rw [T2.log_det_szGram_div _ (Pr.T u) hT hcard, Fintype.card_coe, hPr.vT_card u] at key
  rw [(MramH_numbers W Ch hX u).1]
  exact key
end Formalism.L2.Col
