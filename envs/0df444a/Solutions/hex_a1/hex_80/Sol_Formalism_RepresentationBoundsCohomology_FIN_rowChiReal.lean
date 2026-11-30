-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.FIN.rowChiReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:07:55.531664+00:00
-- url     : https://prove2.me/submissions/444b9eb8-1ee3-46fb-b092-590186ebcfc4

import Definitions.hex_fb.hex_12.Def_Formalism_WachLatticeTwists_RealClassMaps_Statement
import Definitions.hex_dc.hex_41.Def_Formalism_WachLatticeTwists_ShapeRowIsomorphisms_Imports
import Definitions.hex_73.hex_2a.Def_Formalism_WachLatticeTwists_CupProductVanishing_Imports
import Definitions.hex_78.hex_cf.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_RowChiReal
import Theorems.hex_0c.hex_8b.Thm_Formalism_RepresentationBoundsCohomology_LocallyConstantCohomology_shapeDec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.RepresentationBoundsCohomology.T2
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open ReciprocityTheory.ChartRestriction.T2 (GK PadicCoeff FracTop IsCyc IsCycOn IsFGTop cupFG RealLatG fracBilinear)
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.FIN
set_option maxHeartbeats 1000000
namespace Formalism.RepresentationBoundsCohomology.FIN
theorem _root_.solution : StatRowChiReal := by
  intro p _ O _ _ _ _ _ hinj Ek Ω _ _ _ _ _ Aw hp pl hpl A T' _ _ _ _ M _ _ _ _ r χ E ε e hcyc hM hact F hF1 hF0
    uu ww s m d U hTB
  obtain ⟨sh1, sh0⟩ := shapeDec p O hinj Ek Ω Aw hp pl hpl A T' M r χ ε e hcyc hM hact
  refine ⟨?_, hTB, ?_⟩
  · rcases Nat.eq_zero_or_pos e with he | he
    · rw [hF0 he]; exact inf_le_left
    · rw [hF1 he]; exact bot_le
  · rcases Nat.eq_zero_or_pos e with he | he
    · have := sh0 he
      rw [hF0 he]
      unfold QuotShape at this ⊢
      rwa [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
    · rw [hF1 he]; exact sh1 he
end Formalism.RepresentationBoundsCohomology.FIN
