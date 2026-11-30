-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Ln34_ModelFPf_LamPS___efbd0297f25a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:21:03.744436+00:00
-- url     : https://prove2.me/submissions/feac6792-88f6-40b9-af55-0c959b6d4cf6

import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfA
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_4c.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfB
import Theorems.hex_7a.hex_ce.Thm_P2M_Formalism_MainNotions_N_Ln34_ModelFPf__span___8fe50a960288
import Theorems.hex_44.hex_f6.Thm_P2M_Formalism_MainNotions_N_Ln34_ModelFPf_DelS___534c384d3e7b
import Theorems.hex_e1.hex_42.Thm_Formalism_MainNotions_N_Ln34_mem_DelS
import Theorems.hex_42.hex_65.Thm_Formalism_MainNotions_N_Ln34_mem_LamPS
import Theorems.hex_e3.hex_58.Thm_P2M_Formalism_MainNotions_N_Ln34__D_letE_6197570e5e3b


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
theorem _root_.solution {u u' : LetA O n} (huu : u' * u = 1) (hγE : W.γA W.gamK Eπ = u * Eπ) {y : W.DD T}
    (hy : y ∈ LamPS W T Eπ h' c) : W.γD T W.gamK y ∈ LamPS W T Eπ h' c := by
  rw [mem_LamPS] at hy ⊢
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · have e : Eπ ^ h' = u' ^ h' * W.γA W.gamK (Eπ ^ h') := by
      rw [map_pow, hγE, mul_pow, ← mul_assoc, ← mul_pow, huu, one_pow, one_mul]
    rw [e, mul_smul, ← Formalism.MainNotions.LiftingTheory.wmap_γD_smul]
    exact Submodule.smul_mem _ _ (φspan_γ W T c _ h1)
  · exact (mem_DelS W T _).1 (DelS_γ W T _ ((mem_DelS W T y).2 h2))
  · rw [← γD_letE, h3]
end Formalism.MainNotions.N.Ln34.ModelFPf
