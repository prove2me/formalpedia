-- Prove2me | solution 1 for PositivityTheory.HtPt.Rd.IsChain.sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:23:57.208458+00:00
-- url     : https://prove2.me/submissions/387fcdcf-1003-4afb-b445-4fcb7f8f6d6a

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_aa.hex_ff.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RdBase
import Definitions.hex_f2.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterExistsStatement
import Definitions.hex_c6.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderSubgroupRestrictionStatement
import Definitions.hex_b6.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderSubgroupTranslationStatement
import Definitions.hex_83.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderFundamentalIdealStatement
import Definitions.hex_c4.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderSubgroupCharactersStatement
import Definitions.hex_65.hex_8b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RdChain
import Theorems.hex_4b.hex_7d.Thm_PositivityTheory_HtPt_Rd_IsChain_mem
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rd
variable {F : Type} [Field F] {N : Type} [AddCommGroup N] [Module F N]
open Classical
namespace PositivityTheory.HtPt.Rd
namespace IsChain
theorem _root_.solution {n : ℕ} {K : ℕ → Submodule F N} {t : ℕ → N} (h : IsChain n K t) (j : ℕ) :
    IsChain (min j n) (fun i => (K i).comap (K j).subtype)
      (fun i => if hi : t i ∈ K j then ⟨t i, hi⟩ else 0) where
  mono := fun a b hab => Submodule.comap_mono (h.mono hab)
  zero := by simp [h.zero]
  top := by
    rw [Submodule.comap_subtype_eq_top]
    rcases le_total j n with h1 | h1
    · rw [min_eq_left h1]
    · rw [min_eq_right h1, h.top]; exact le_top
  succ := fun i hi => by
    apply Submodule.map_injective_of_injective (K j).injective_subtype
    simp only [dif_pos (h.mem hi)]
    rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton, Submodule.map_comap_subtype,
      Submodule.map_comap_subtype, inf_eq_right.2 (h.mono (by omega)),
      inf_eq_right.2 (h.mono (by omega)), h.succ i (by omega)]
    rfl
  notMem := fun i hi hm => by
    apply h.notMem i (by omega)
    simp only [dif_pos (h.mem hi)] at hm
    exact hm
end IsChain
end PositivityTheory.HtPt.Rd
