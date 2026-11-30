-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LineGen.exists_basic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:24:06.950568+00:00
-- url     : https://prove2.me/submissions/73a58897-6bab-4d35-b234-1970d0b4d188

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_71.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PieceLocalizationAtElementStatement
import Definitions.hex_36.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundleGlobalGenerators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LineGen
open GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.LineGen
theorem _root_.solution (hg : IsCptGen ξ) {U : X.Opens} {R : Subring Ω} (hP : IsPiece ξ U R) (p : Cpt ξ)
    (hp : p.1 ∈ U) (V : X.Opens) (hV : p.1 ∈ V) :
    ∃ g ∈ R, g ≠ 0 ∧ unitAt ξ p g ∧ ∀ q : Cpt ξ, q.1 ∈ U → unitAt ξ q g → q.1 ∈ V := by
  obtain ⟨f, hfV, hpf⟩ := hP.affine.exists_basicOpen_le (V := V) ⟨p.1, hV⟩ hp
  have hη : genPt ξ ∈ U := p.2.mem_open U.isOpen hp
  let g : Ω := (Scheme.stalkClosedPointTo ξ).hom (X.presheaf.germ U (genPt ξ) hη f)
  have hgerm : ∀ (q : Cpt ξ) (hq : q.1 ∈ U), genMap ξ q (X.presheaf.germ U q.1 hq f) = g := by
    intro q hq
    show (Scheme.stalkClosedPointTo ξ).hom (X.presheaf.stalkSpecializes q.2 (X.presheaf.germ U q.1 hq f)) = _
    congr 1
    exact X.presheaf.germ_stalkSpecializes_apply hq q.2 f
  have hgR : g ∈ R := (hP.ring g).2 fun q hq => ⟨_, hgerm q hq⟩
  obtain ⟨v, hv⟩ := ((Scheme.mem_basicOpen X f p.1 hp).1 hpf).exists_right_inv
  have h1 : g * genMap ξ p v = 1 := by
    rw [← hgerm p hp, ← map_mul, hv, map_one]
  have hg0 : g ≠ 0 := left_ne_zero_of_mul_eq_one h1
  refine ⟨g, hgR, hg0, ⟨hg0, ⟨_, hgerm p hp⟩, ⟨v, (inv_eq_of_mul_eq_one_right h1).symm⟩⟩, fun q hq hu => ?_⟩
  obtain ⟨-, -, ⟨t, ht⟩⟩ := hu
  refine hfV ((Scheme.mem_basicOpen X f q.1 hq).2 (isUnit_iff_exists_inv.2 ⟨t, hg.inj q ?_⟩))
  rw [map_mul, map_one, hgerm q hq, ht, mul_inv_cancel₀ hg0]
end GlobalTheory.CompanionTheory.Ar.LineGen
