-- Prove2me | solution 1 for GlobalTheory.T.chain_quasicoherent_cover_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T01:39:37.538484+00:00
-- url     : https://prove2.me/submissions/9ed72fcf-0c14-471c-b10f-08a5305ffb44

import Mathlib
import Definitions.hex_d7.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainQuasicoherentCoverUnique
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_6b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainQuasicoherentCoverUniqueStatement
import Theorems.hex_88.hex_0f.Thm_GlobalTheory_ChainDesc_DownAct_map_act
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_8c.hex_45.Thm_GlobalTheory_Serre_Lie_map_act
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
open GlobalTheory.ChainDesc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) (B B' : GlobalTheory.Vert.Model O) (Λ : Type) [CommRing Λ] (h o : ℕ) (Lie Om : AM B Λ) (π : Γ(B.X, ⊤)) (γ : ℕ → Γ(B.X, ⊤)) (M : Λ →+* Matrix (Fin h) (Fin h) ℤ) (C : ChainsBp p h o Lie Om π γ) (f : GlobalTheory.Vert.Model.Hom B' B) (g : ∀ U : AffOp B.X, Γ(B'.X, f.f ⁻¹ᵁ U.1) →+* U.Bp), Lie.V.IsQuasicoherent → Om.V.IsQuasicoherent → IsSys C M → IsCov f g → ∀ (U : AffOp B.X) (S : Set (Γ(Om.V, U.1) × (C U).L 0)) (D : ChainUp p h o Lie Om π γ f (f.f ⁻¹ᵁ U.1)) (a : Λ), IsDown C f g U S D → Submodule.span Γ(B.X, U.1) {w | ∃ s ∈ S, s.1 = w ∧ ∃ s' ∈ S, s'.1 = (Om.ρ a : Om.V ⟶ Om.V).app _ w ∧ s'.2.1 = mv (RingHom.id _) (M a) s.2.1} = ⊤ → D.Map D (RingHom.id _) (M a) ((((pullA f.f).obj Lie).ρ a : ((pullA f.f).obj Lie).V ⟶ ((pullA f.f).obj Lie).V).app _) ((((pullA f.f).obj Om).ρ a : ((pullA f.f).obj Om).V ⟶ ((pullA f.f).obj Om).V).app _) := by
  first | exact @GlobalTheory.ChainDesc.DownAct.map_act | exact GlobalTheory.ChainDesc.DownAct.map_act | (intros; apply GlobalTheory.ChainDesc.DownAct.map_act <;> assumption)
end _root_.GlobalTheory.T
