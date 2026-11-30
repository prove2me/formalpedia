-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Ln34_framepf___JP_f2a587178aa1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:00:35.583631+00:00
-- url     : https://prove2.me/submissions/caf9575f-de63-49dc-b880-16f804539ed6

import Definitions.hex_92.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfNat
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_23.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfEqv
import Theorems.hex_47.hex_1a.Thm_Formalism_MainNotions_N_Ln34_framepf_PcS_smul
import Theorems.hex_85.hex_c0.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf__D_PcS_e98998e4fa35
import Theorems.hex_3d.hex_34.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf___JJ_67ccc20ec645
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
variable {f t t' : LetA O n} (hfΔ : f ∈ W.AΔ) (hf : W.γA W.gamK π' = π' * f)
    (htΔ : t ∈ W.AΔ) (ht : W.γA W.gamK Eπ = Eπ * t)
    (ht'Δ : t' ∈ W.AΔ) (ht' : Eπ = W.γA W.gamK Eπ * t')
include hfΔ hf htΔ ht
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution {y : W.DD T} (hy : y ∈ JP W T π' Eπ h' M c) :
    W.γD T W.gamK y ∈ JP W T π' Eπ h' M c := by
  obtain ⟨p, hp, rfl⟩ := hy
  refine ⟨(f ^ M * t ^ (3 * h')) • W.γD T W.gamK p, framepf_PcS_smul c
    (W.AΔ.mul_mem (W.AΔ.pow_mem hfΔ _) (W.AΔ.pow_mem htΔ _)) (framepf_γD_PcS c _ hp), ?_⟩
  show (π' ^ M * Eπ ^ (3 * h')) • _ = W.γD T W.gamK ((π' ^ M * Eπ ^ (3 * h')) • p)
  rw [gradNPf_γD_smul, framepf_γ_JJ π' Eπ h' M hf ht, mul_smul (π' ^ M * Eπ ^ (3 * h'))]
  rfl
end Formalism.MainNotions.N.Ln34
