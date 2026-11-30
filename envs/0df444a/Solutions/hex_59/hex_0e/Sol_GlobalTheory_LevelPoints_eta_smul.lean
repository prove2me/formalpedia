-- Prove2me | solution 1 for GlobalTheory.LevelPoints.eta_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:04:26.479384+00:00
-- url     : https://prove2.me/submissions/96a24a34-3e82-407a-accf-d752eec19483

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocallyNoetherian
import Definitions.hex_2a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLiftClosedImmersionOfDense
import Definitions.hex_d3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ModuliUnivEtaKilled
import Theorems.hex_21.hex_1c.Thm_GlobalTheory_LevelPoints_section_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.LevelPoints
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {B : Type} [CommRing B] {b : Base l B} {S : Scheme.{0}} {s : S ⟶ Sp B}
namespace GlobalTheory.LevelPoints
theorem _root_.solution [IsReduced S] (o : Obj D l b s) (c : 𝓞 E) (a : D.La) :
    o.eta (c • a) = o.eta a ≫ o.t.act.act c := by
  have := o.proper
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (l.coprime ▸ Submodule.mem_top :
    (1 : 𝓞 E) ∈ l.Mb ⊔ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E))
  have key : ∀ a : D.La, o.eta a = o.eta (v • a) := fun a => by
    conv_lhs => rw [← one_smul (𝓞 E) a, ← huv, add_smul, o.eta_add,
      o.eta_ker _ (Submodule.smul_mem_smul hu Submodule.mem_top), _root_.one_mul]
  refine section_ext _ _ fun k _ _ x => ?_
  obtain ⟨-, I, -, -, hI⟩ := o.geom k x (Spec.preimage (x ≫ s)).hom (by
    rw [spMap, CommRingCat.ofHom_hom, Spec.map_preimage])
  rw [key a, key (c • a), ← Category.assoc, hI _ (Submodule.smul_mem_smul hv Submodule.mem_top),
    hI _ (Submodule.smul_mem_smul hv Submodule.mem_top), smul_comm v c a, I.lin]
end GlobalTheory.LevelPoints
