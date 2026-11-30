-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.ModelFPf.JP_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:47:50.953409+00:00
-- url     : https://prove2.me/submissions/ad0d1b98-0067-487f-9658-6d9fb472c6f0

import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfA
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_4c.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfB
import Theorems.hex_3f.hex_89.Thm_P2M_Formalism_MainNotions_N_Ln34_ModelFPf_E___span_149d13016948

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
theorem _root_.solution {w w' : LetA O n} (hww : w' * w = 1) (hQ : W.Q = w * Eπ)
    (h5 : ∀ x ∈ W.Nl T (c - 1), W.Q ^ h' • W.φD T x ∈ W.N T) (M j : ℕ) (hj : j ≤ M) {y : W.DD T}
    (hy : y ∈ JP W T π' Eπ h' M c) : ∃ z ∈ W.N T, y = π' ^ j • z := by
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hy
  have hpφ : p ∈ Formalism.MainNotions.DeltaInvariantLattices.φspan W T (W.Nl T (c - 1)) := hp.1.1
  refine ⟨(π' ^ (M - j) * Eπ ^ (2 * h')) • (Eπ ^ h' • p),
    Submodule.smul_mem _ _ (Eπ_φspan W T Eπ h' c hww hQ h5 hpφ), ?_⟩
  show (π' ^ M * Eπ ^ (3 * h')) • p = _
  rw [smul_smul, smul_smul]
  congr 1
  rw [show 3 * h' = 2 * h' + h' by ring, pow_add Eπ]
  conv_lhs => rw [show M = j + (M - j) by omega, pow_add]
  ring
end Formalism.MainNotions.N.Ln34.ModelFPf
