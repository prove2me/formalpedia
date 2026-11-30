-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Ln34_framepf__D_PcS_e98998e4fa35
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:51:22.527691+00:00
-- url     : https://prove2.me/submissions/9911a113-0e79-4648-82e5-19b8a6b50ad8

import Definitions.hex_92.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfNat
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_23.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfEqv
import Theorems.hex_07.hex_47.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_clear
import Theorems.hex_40.hex_cc.Thm_Formalism_MainNotions_LiftingTheory_GammaEquationHypotheses_clear
import Theorems.hex_e3.hex_58.Thm_P2M_Formalism_MainNotions_N_Ln34__D_letE_6197570e5e3b
import Theorems.hex_b8.hex_14.Thm_P2M_Formalism_MainNotions_N_Ln34_gradNPf_DelS___881cb6662a0c
import Theorems.hex_b3.hex_cc.Thm_P2M_Formalism_MainNotions_N_Ln34_gradNPf__D_smul_fd9c134e926d
import Theorems.hex_71.hex_20.Thm_P2M_Formalism_MainNotions_N_Ln34_gradNPf_letS___93df763808f8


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
theorem _root_.solution (g : W.Gam) {p : W.DD T} (hp : p ∈ PcS W T c) : W.γD T g p ∈ PcS W T c := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  refine ⟨⟨?_, gradNPf_DelS_γ W T g h2⟩, gradNPf_letS_γ W T g c h3⟩
  show W.γD T g p ∈ Formalism.MainNotions.DeltaInvariantLattices.φspan W T (W.Nl T (c - 1))
  have h1' : p ∈ Formalism.MainNotions.DeltaInvariantLattices.φspan W T (W.Nl T (c - 1)) := h1
  clear h1 h2 h3
  induction h1' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hx
    rw [← W.φγ_comm]
    exact Submodule.subset_span ⟨_, ⟨W.γD T g z, W.N_Γ T g z hz, (γD_letE W T g _ z).symm⟩, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul s x _ hx => rw [gradNPf_γD_smul]; exact Submodule.smul_mem _ _ hx
end Formalism.MainNotions.N.Ln34
