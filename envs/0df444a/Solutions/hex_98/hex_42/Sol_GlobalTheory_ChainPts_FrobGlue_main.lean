-- Prove2me | solution 1 for GlobalTheory.ChainPts.FrobGlue.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T02:24:57.638045+00:00
-- url     : https://prove2.me/submissions/4474e4c0-6f7a-42fa-b6a4-78b6f58307a9

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_fd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrob
import Definitions.hex_14.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrobLinSig
import Definitions.hex_f6.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomOfBasis
import Definitions.hex_f9.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveMapsGlueAffineCover
import Theorems.hex_6d.hex_4f.Thm_GlobalTheory_ChainPts_FrobGlue_glue
import Theorems.hex_02.hex_de.Thm_GlobalTheory_ChainPts_FrobGlue_exists_iter
import Theorems.hex_2d.hex_6d.Thm_GlobalTheory_FieldModel_HasModel_glue
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_a4.hex_19.Thm_GlobalTheory_GlueTwoLB_glue
import Theorems.hex_9c.hex_11.Thm_GlobalTheory_KS_GlueDer_glue
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_23.hex_96.Thm_GlobalTheory_RepUniq_NoZero_glue
import Theorems.hex_99.hex_94.Thm_GlobalTheory_UU_SymSec_glue
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue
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
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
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
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.FrobGlue
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] {B : GlobalTheory.Vert.Model O}
  {Λ : Type} [CommRing Λ] (hp : (p : Γ((fibI p B).subscheme, ⊤)) = 0)
namespace GlobalTheory.ChainPts.FrobGlue
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] (B : GlobalTheory.Vert.Model O) (Λ : Type) [CommRing Λ] (hp : (p : Γ((fibI p B).subscheme, ⊤)) = 0) (F G : AM B Λ) [F.V.IsQuasicoherent] [G.V.IsQuasicoherent] (I : Type) (V : I → B.X.Opens) (k : ℕ) (ψ : ∀ i, Γ(F.V, V i) →+ Γ(G.V, V i)), (∀ i, IsAffineOpen (V i)) → (∀ x : B.X, ∃ i, x ∈ V i) → (∀ i i', IsAffineOpen (V i ⊓ V i')) → (∀ i, IsFrobLin Γ(B.X, V i) p (p ^ (k + 1)) (ψ i)) → (∀ i i', ∃ χ : Γ(F.V, V i ⊓ V i') →+ Γ(G.V, V i ⊓ V i'), IsFrobLin Γ(B.X, V i ⊓ V i') p (p ^ (k + 1)) χ ∧ (∀ s, χ (resM F.V inf_le_left s) = resM G.V inf_le_left (ψ i s)) ∧ ∀ s, χ (resM F.V inf_le_right s) = resM G.V inf_le_right (ψ i' s)) → (∀ (i : I) (a : Λ) (s : Γ(F.V, V i)), ψ i ((F.ρ a : F.V ⟶ F.V).app _ s) = (G.ρ a : G.V ⟶ G.V).app _ (ψ i s)) → Nonempty ((frobA p hp)^[k + 1] F ≅ G) := by
  intro O _ _ _ p _ B Λ _ hp F G hF _ I V k ψ hV hc hVV hψ hχ hρ
  obtain ⟨h₁, τ, hτ⟩ := exists_iter p hp F hF k
  exact glue p F _ G (k + 1) τ hτ I V ψ hV hc hVV hψ hχ hρ
end GlobalTheory.ChainPts.FrobGlue
