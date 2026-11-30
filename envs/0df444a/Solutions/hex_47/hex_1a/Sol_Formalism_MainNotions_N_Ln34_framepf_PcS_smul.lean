-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.framepf_PcS_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:38:46.250623+00:00
-- url     : https://prove2.me/submissions/04b59a58-1d3f-4055-83ac-df6774c27c2f

import Definitions.hex_92.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfNat
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_23.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfEqv
import Theorems.hex_e1.hex_42.Thm_Formalism_MainNotions_N_Ln34_mem_DelS
import Theorems.hex_6c.hex_66.Thm_Formalism_MainNotions_N_Ln34_mem_letS
import Theorems.hex_b3.hex_cc.Thm_P2M_Formalism_MainNotions_N_Ln34_gradNPf__D_smul_fd9c134e926d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n}
variable {T : LocLat G Qp LL O} (π' Eπ : LetA O n) (h' M : ℕ) (c : ZMod n)
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution {a : LetA O n} (ha : a ∈ W.AΔ) {p : W.DD T} (hp : p ∈ PcS W T c) :
    a • p ∈ PcS W T c := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  refine ⟨⟨(Formalism.MainNotions.DeltaInvariantLattices.φspan W T (W.Nl T (c - 1))).smul_mem a h1, (mem_DelS W T _).2 fun δ hδ => ?_⟩,
    (mem_letS W T c _).2 ?_⟩
  · rw [gradNPf_γD_smul, ha δ hδ, (mem_DelS W T p).1 h2 δ hδ]
  · rw [smul_comm, (mem_letS W T c p).1 h3]
end Formalism.MainNotions.N.Ln34
