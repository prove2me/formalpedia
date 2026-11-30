-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Ln34_ModelFPf_LamLA___bccc3cc2cd2d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:12:24.715127+00:00
-- url     : https://prove2.me/submissions/7a54ee7f-7a60-4e67-87b1-950e293e094c

import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfA
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_4c.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfB
import Theorems.hex_a8.hex_90.Thm_Formalism_MainNotions_N_Ln34_ModelFPf_smulLA_smulLA
import Theorems.hex_e2.hex_8b.Thm_P2M_Formalism_MainNotions_N_Ln34_ModelFPf__LA_smulLA_52279c5738eb
import Theorems.hex_cf.hex_19.Thm_Formalism_MainNotions_N_Ln34_ModelFPf_range_smul
import Theorems.hex_c8.hex_77.Thm_P2M_Formalism_MainNotions_N_Ln34_ModelFPf_range___bee993d5fd79
import Theorems.hex_8f.hex_3d.Thm_Formalism_MainNotions_N_Ln34_ModelFPf_mem_LamLA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.ModelFPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
    (T : LocLat G Qp LL O) (π' Eπ : LetA O n) (h' : ℕ) (c : ZMod n)
namespace Formalism.MainNotions.N.Ln34.ModelFPf
theorem _root_.solution {u u' : LetA O n} (hu' : u' ∈ W.AΔ) (huu : u' * u = 1)
    (hγE : W.γA W.gamK Eπ = u * Eπ) {x : LA W T π' c} (hx : x ∈ LamLA W T π' Eπ h' c ⊤) :
    γLA W T π' c x ∈ LamLA W T π' Eπ h' c ⊤ := by
  rw [mem_LamLA]
  have h1 : Eπ ^ h' = u' ^ h' * W.γA W.gamK (Eπ ^ h') := by
    rw [map_pow, hγE, mul_pow, ← mul_assoc, ← mul_pow, huu, one_pow, one_mul]
  rw [h1, ← smulLA_smulLA, ← γLA_smulLA]
  exact range_smul W T π' c (W.AΔ.pow_mem hu' h') (range_γ W T π' c hx)
end Formalism.MainNotions.N.Ln34.ModelFPf
