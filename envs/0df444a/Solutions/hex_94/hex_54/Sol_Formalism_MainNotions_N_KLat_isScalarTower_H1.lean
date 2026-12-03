-- Prove2me | solution 1 for Formalism.MainNotions.N.KLat.isScalarTower_H1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:36:36.69882+00:00
-- url     : https://prove2.me/submissions/5528516e-e548-4ead-8d34-682b59953774

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLat
open Matrix
open Formalism.NG Formalism.RepresentationBoundsCohomology.LOC Formalism.RepresentationBoundsCohomology.FIN Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology ReciprocityTheory.Gal
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] {V : Type} [AddCommGroup V] [Module O V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [TopologicalSpace O] [ContinuousSMul O V] [Module (FractionRing O) V] [IsScalarTower O (FractionRing O) V]
  (ρ : Representation O Γ V) (hcs : ContinuousConstSMul (FractionRing O) V)
  (hρ : ∀ g (c : FractionRing O) v, ρ g (c • v) = c • ρ g v)
namespace Formalism.MainNotions.N.KLat
theorem _root_.solution :
    @IsScalarTower O (FractionRing O) (H1 ρ) _ (moduleH1FractionField ρ hcs hρ).toSMul _ := by
  letI := moduleH1FractionField ρ hcs hρ
  refine ⟨fun o c x => ?_⟩
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    change Submodule.mapQ _ _ (zsm ρ hcs hρ (o • c)) (zsm_B ρ hcs hρ (o • c)) (Submodule.Quotient.mk z) =
      o • Submodule.mapQ _ _ (zsm ρ hcs hρ c) (zsm_B ρ hcs hρ c) (Submodule.Quotient.mk z)
    rw [Submodule.mapQ_apply, Submodule.mapQ_apply, ← Submodule.Quotient.mk_smul]
    congr 1
    apply Subtype.ext
    funext g
    exact smul_assoc o c ((z : Γ → V) g)
end Formalism.MainNotions.N.KLat
