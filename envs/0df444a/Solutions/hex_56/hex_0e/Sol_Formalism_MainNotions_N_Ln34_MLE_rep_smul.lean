-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.MLE.rep_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:43:16.26463+00:00
-- url     : https://prove2.me/submissions/091bf294-9c11-45d9-a89b-c0bcaf8dae97

import Definitions.hex_5c.hex_5c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfC
import Definitions.hex_d6.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfE
import Theorems.hex_78.hex_69.Thm_Formalism_MainNotions_N_Ln34_MLE_smulLA_tmul
import Theorems.hex_24.hex_fc.Thm_Formalism_MainNotions_N_Ln34_MLE_smulLA_smulLA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.MLE
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (π' Eπ : LetA O n) (h' : ℕ) (c : ZMod n)
namespace Formalism.MainNotions.N.Ln34.MLE
theorem _root_.solution {x : LA W T π' c} {m : ℕ} {a : Fin m → ↥W.AΔ} {y : Fin m → W.DD T}
    (h : IsRepL W T π' Eπ h' c x a y) {b : LetA O n} (hb : b ∈ W.AΔ) :
    IsRepL W T π' Eπ h' c (smulLA W T π' c b x) (fun j => ⟨b * a j, W.AΔ.mul_mem hb (a j).2⟩) y := by
  obtain ⟨hy, hx⟩ := h
  refine ⟨hy, ?_⟩
  rw [smulLA_smulLA, mul_comm, ← smulLA_smulLA, hx, map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [smulLA_tmul, ← map_mul]
  congr 2
  ring
end Formalism.MainNotions.N.Ln34.MLE
