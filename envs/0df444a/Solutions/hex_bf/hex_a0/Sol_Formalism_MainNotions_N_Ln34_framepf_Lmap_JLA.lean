-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.framepf_Lmap_JLA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:39:20.258557+00:00
-- url     : https://prove2.me/submissions/be2b45a0-6fac-4e38-81b5-db1f990f0926

import Definitions.hex_8b.hex_4f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfPhi
import Definitions.hex_ab.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_InvLiftPfA
import Definitions.hex_eb.hex_95.Def_Formalism_SharpRestriction_LevelLetterCocycles_ClassMapStep
import Definitions.hex_92.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfNat
import Theorems.hex_ae.hex_5f.Thm_Formalism_MainNotions_N_Ln34_framepf_Lmap_smulLA
import Theorems.hex_f2.hex_a7.Thm_Formalism_MainNotions_N_Ln34_framepf_Lmap_toLA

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
variable {T₁ T₂ : LocLat G Qp LL O} (f : LatHom T₁.L T₂.L)
    (hfN : ∀ x ∈ W.N T₁, W.map f x ∈ W.N T₂) (π' : LetA O n) (c : ZMod n)
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (Eπ : LetA O n) (h' M : ℕ) {x : LA W T₁ π' c}
    (hx : x ∈ JLA W T₁ π' Eπ h' M c) :
    (framepf_Lmap f hfN π' c).lTensor W.EE x ∈ JLA W T₂ π' Eπ h' M c := by
  obtain ⟨t, ht, rfl⟩ := hx
  rw [framepf_Lmap_smulLA]
  exact ⟨_, framepf_Lmap_toLA f hfN π' c ht, rfl⟩
end Formalism.MainNotions.N.Ln34
