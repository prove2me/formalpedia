-- Prove2me | solution 1 for GlobalTheory.GO.PSys.comp_mk_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:06:10.880526+00:00
-- url     : https://prove2.me/submissions/7ebf6aae-cad9-415d-9ddc-9342fd97241b

import Mathlib
import Definitions.hex_b5.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_DataGChain
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GO
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
open GlobalTheory.GO.PSys
variable {X : Fields} {n : ℕ} {lam : X.Tau → DomWeight n} {S : GSD X.K} (Y : PSys X n p lam S)
namespace GlobalTheory.GO.PSys
theorem _root_.solution (d d' : S.D) :
    (Quot.mk _ d : Y.Comp) = Quot.mk _ d' ↔ ∃ g : S.G, Y.Aw (g • d) d' := by
  have he : Equivalence fun d d' : S.D => ∃ g : S.G, Y.Aw (g • d) d' :=
    ⟨fun d => ⟨1, by rw [one_smul]; exact Y.aw_equiv.refl d⟩,
      fun ⟨g, h⟩ => ⟨g⁻¹, by
        have h1 := Y.aw_smul g⁻¹ _ _ h
        rw [inv_smul_smul] at h1
        exact Y.aw_equiv.symm h1⟩,
      fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, by
        rw [mul_smul]
        exact Y.aw_equiv.trans (Y.aw_smul g' _ _ h) h'⟩⟩
  exact Quot.eq.trans he.eqvGen_iff
end GlobalTheory.GO.PSys
