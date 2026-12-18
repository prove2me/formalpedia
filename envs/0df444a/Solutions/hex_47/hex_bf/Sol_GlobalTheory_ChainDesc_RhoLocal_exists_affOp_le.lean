-- Prove2me | solution 1 for GlobalTheory.ChainDesc.RhoLocal.exists_affOp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T00:59:58.78449+00:00
-- url     : https://prove2.me/submissions/401ffd31-90f2-4246-9bcc-3a1fe0882b98

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_6b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSmulMemOfMemSpanImage
import Definitions.hex_35.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverExact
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
open GlobalTheory GlobalTheory.ChainDesc GlobalTheory.ChainDesc.RhoLocal
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B B' : Vert.Model O} {Λ : Type} [CommRing Λ]
  {p h o : ℕ} {Lie Om : AM B Λ} {π : Γ(B.X, ⊤)} {γ : ℕ → Γ(B.X, ⊤)} {C : ChainsBp p h o Lie Om π γ}
  {M : Λ →+* Matrix (Fin h) (Fin h) ℤ} {f : Vert.Model.Hom B' B} {g : ∀ U : AffOp B.X, Γ(B'.X, f.f ⁻¹ᵁ U.1) →+* U.Bp}
variable {E : B'.X.Modules} {ι : E ⟶ freeModule B'.X (Fin h)} {Q : AM B' Λ} {t : E ⟶ Q.V} {j : (pullA f.f).obj Lie ⟶ Q}
namespace GlobalTheory.ChainDesc.RhoLocal
theorem _root_.solution {W : B.X.Opens} {z : B.X} (hz : z ∈ W) : ∃ U : AffOp B.X, z ∈ U.1 ∧ U.1 ≤ W := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, hVle⟩ := B.X.isBasis_affineOpens.exists_subset_of_mem_open hz W.2
  exact ⟨⟨V, hV, ⟨⟨z, hzV⟩⟩⟩, hzV, hVle⟩
end GlobalTheory.ChainDesc.RhoLocal
