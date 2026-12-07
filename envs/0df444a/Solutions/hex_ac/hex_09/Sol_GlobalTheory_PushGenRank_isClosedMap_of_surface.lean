-- Prove2me | solution 1 for GlobalTheory.PushGenRank.isClosedMap_of_surface
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:19:50.716494+00:00
-- url     : https://prove2.me/submissions/51306440-3b24-4919-b14f-d758ce2af51f

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Definitions.hex_34.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFiniteCompDegreeMul
import Definitions.hex_2f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointPreimageGenericStatement
import Definitions.hex_07.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericRankPushforwardStatement
import Definitions.hex_f0.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenRankPushforwardAmpleTwist
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PushGenRank
namespace GlobalTheory.PushGenRank
theorem _root_.solution (k : Type) [Field k] (T T' : Scheme.{0}) [Algebra k Γ(T, ⊤)]
    [Algebra k Γ(T', ⊤)] [IsIntegral T] [IsIntegral T'] (hT : IsProjSurface k T)
    (hT' : IsProjSurface k T') (ρ : T' ⟶ T) (hρ : ρ ≫ strHom k T = strHom k T') :
    IsClosedMap ρ.base := by
  have hP : ∀ (S : Scheme.{0}) (f : S ⟶ Sp k), IsProjOver f → IsProper f := by
    rintro S f ⟨N, i, hi, rfl⟩
    haveI := ReciprocityTheory.ChartRestriction.G.Geo.Tor.isProper_str k N
    infer_instance
  haveI := hP _ _ hT.isProjOver
  haveI : IsProper (ρ ≫ strHom k T) := hρ ▸ hP _ _ hT'.isProjOver
  haveI : IsProper ρ := IsProper.of_comp ρ (strHom k T)
  exact ρ.isClosedMap
end GlobalTheory.PushGenRank
