-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.UniversalLiftFrames.gam_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:31:00.852319+00:00
-- url     : https://prove2.me/submissions/e3d2f4e6-38be-49c3-8f88-7c0d723f0c28

import Definitions.hex_12.hex_7c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionHypothesis
import Definitions.hex_1e.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelQPfA
import Definitions.hex_4c.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfB
import Definitions.hex_ea.hex_7c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U3upPfFilCAnti
import Definitions.hex_e1.hex_42.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SatDVR
import Definitions.hex_50.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_Imports
import Definitions.hex_f7.hex_5f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_AevalMemOfStable
import Definitions.hex_43.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DecompCoord
import Definitions.hex_26.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UniversalLiftFrame
import Theorems.hex_e6.hex_9c.Thm_Formalism_MainNotions_N_Ln34_mem_InvS
import Theorems.hex_54.hex_85.Thm_P2M_Formalism_MainNotions_N_Ln34_ModelFPf_LamLA___bccc3cc2cd2d
import Theorems.hex_b2.hex_f8.Thm_P2M_Formalism_MainNotions_N_Ln34_ModelFPf_LamPS___efbd0297f25a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UniversalLiftFrames
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {W}
namespace Formalism.MainNotions.N.Ln34.UniversalLiftFrames
theorem _root_.solution {T : LocLat G Qp LL O} (Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop)
    (π' Eπ : LetA O n) (h' M σ : ℕ) (c : ZMod n) (α : FrA W π' Eπ h' M c) (β : FrB W π' Eπ h' M c)
    (hIF : IsFrame W Pt π' Eπ h' M σ c α β)
    (hcr : IsCrys PD T.ρ) (hjump : ∀ τ, JumpsInV PD T.ρ τ (Set.Icc (-(h' : ℤ)) h'))
    (hMF : ModelF W T Pt π' Eπ h' M c α β) (hM1 : 1 ≤ M)
    {uE uE' : LetA O n} (huE'Δ : uE' ∈ W.AΔ) (huu : uE' * uE = 1) (hγE : W.γA W.gamK Eπ = uE * Eπ)
    (w : W.DD T) (hw : w ∈ InvS W T π' Eπ h' 1 c) (b₀ : LA W T π' c) (hb₀ : b₀ ∈ LamLA W T π' Eπ h' c ⊤)
    (hβ : β T ⟨w, (Submodule.mem_inf.mp hw).1⟩ = mkLA W T π' Eπ h' M c b₀ hb₀) :
    γLA W T π' c b₀ - b₀ ∈ piNL W T Pt π' Eπ h' c 1 := by
  obtain ⟨-, -, -, -, -, -, -, hβγ, -⟩ := hIF.1 T hcr hjump
  have hwL : w ∈ LamPS W T Eπ h' c := (Submodule.mem_inf.mp hw).1
  have hgw : W.γD T W.gamK w ∈ LamPS W T Eπ h' c :=
    ModelFPf.LamPS_γ (W := W) (T := T) (Eπ := Eπ) (h' := h') (c := c) huu hγE hwL
  have hgb : γLA W T π' c b₀ ∈ LamLA W T π' Eπ h' c ⊤ :=
    ModelFPf.LamLA_γ (W := W) (T := T) (π' := π') (Eπ := Eπ) (h' := h') (c := c) huE'Δ huu hγE hb₀
  have h1 := hβγ w hwL b₀ hb₀ hβ hgw hgb
  have hsub : W.γD T W.gamK w - w ∈ LamPS W T Eπ h' c := Submodule.sub_mem _ hgw hwL
  have hβs : β T ⟨W.γD T W.gamK w - w, hsub⟩ =
      mkLA W T π' Eπ h' M c (γLA W T π' c b₀ - b₀) (Submodule.sub_mem _ hgb hb₀) := by
    have e : (⟨W.γD T W.gamK w - w, hsub⟩ : ↥(LamPS W T Eπ h' c)) = ⟨_, hgw⟩ - ⟨w, hwL⟩ := rfl
    rw [e, map_sub, h1, hβ]
    rfl
  have hy : W.γD T W.gamK w - w ∈ PiNS W T π' 1 := ((mem_InvS W T π' Eπ h' 1 c w).1 hw).2
  exact (hMF.2.2.1 1 le_rfl hM1).2 _ hsub _ _ hβs hy
end Formalism.MainNotions.N.Ln34.UniversalLiftFrames
