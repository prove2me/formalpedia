-- Prove2me | solution 1 for P2M_GlobalTheory_TuplePoint_valMap_eval_Hom_f4d2552df55f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:21:08.930794+00:00
-- url     : https://prove2.me/submissions/cd35126c-fb17-4a2e-880c-1f2b4c1fb383

import Mathlib
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Theorems.hex_3b.hex_70.Thm_GlobalTheory_TuplePoint_valMap_baseRingHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG valR lbPow LBIso)
open ReciprocityTheory.ChartRestriction.G.Semi (LB res pullU)
open GlobalTheory.QCoh.Qcqs GlobalTheory.ProjSpace GlobalTheory.Points
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.TuplePoint
variable {L : Type} [Field L] {X Y : Scheme.{0}}
variable {o : Type} [CommRing o] [Algebra o L]
namespace GlobalTheory.TuplePoint
theorem _root_.solution {σ : Type*} {η : Sp L ⟶ X} {f : X ⟶ Sp o}
    (hf : η ≫ f = spMap (algebraMap o L)) {W : X.Opens} (h : ⊤ ≤ η ⁻¹ᵁ W) (u : σ → Γ(X, W))
    (p : MvPolynomial σ o) :
    (valMap η W h).hom (eval₂Hom (baseRingHom f W).hom u p) =
      aeval (fun k => valR η W (u k)) p := by
  rw [MvPolynomial.map_eval₂Hom, MvPolynomial.aeval_def]
  have hc : (valMap η W h).hom.comp (baseRingHom f W).hom = algebraMap o L :=
    RingHom.ext (valMap_baseRingHom hf h)
  have hv : (fun k => (valMap η W h).hom (u k)) = fun k => valR η W (u k) :=
    funext fun k => (valR_eq η W h (u k)).symm
  rw [hc, hv, MvPolynomial.coe_eval₂Hom]
end GlobalTheory.TuplePoint
